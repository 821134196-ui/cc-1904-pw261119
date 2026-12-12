(* driver.ml : executable validation of the extracted, mechanically verified
   model (see ../coq/Model.v and ../coq/Extract.v).

   Workload.  The 200,000 events are organised into converged rounds that
   mirror a real deployment: a burst of cross-node writes and heartbeats,
   long-lived snapshots opened at chosen points, then a full heartbeat
   convergence so the freshness gate opens and safe GC can reclaim old
   versions.  Open snapshots pin an earlier lower bound and are checked
   before/after every GC.

   Runtime assertions (each is the executable form of a Coq theorem):
     1. every open snapshot reads the identical version set before and
        after every safe GC (gc_safe_keeps_read_set);
     2. an active (not fully acknowledged) write is never reclaimed by the
        freshness-gated policy (active_write_not_removable);
     3. counterexample: with a late heartbeat the safe policy blocks while
        the relaxed policy deletes the active write;
     4. pin omission: the correct policy keeps the history a snapshot reads,
        while the un-pinned watermark would remove it.

   Peak resident memory is read from /proc/self/status (VmHWM). *)

open Model_support
open Verified_model

let total_events = 200_000

(* Deterministic LCG so the run is fully reproducible. *)
let rng_state = ref 0x1234_5678
let next_rand () =
  rng_state := (!rng_state * 1103515245 + 12345) land 0x7fff_ffff;
  !rng_state
let rand_node () =
  match next_rand () mod 3 with 0 -> Node0 | 1 -> Node1 | _ -> Node2
let rand_other n =
  let j = next_rand () mod 2 in
  match n with
  | Node0 -> if j = 0 then Node1 else Node2
  | Node1 -> if j = 0 then Node0 else Node2
  | Node2 -> if j = 0 then Node0 else Node1

let in_list x = List.exists (fun y -> y = x)

let read_vm_hwm_kb () =
  try
    let ic = open_in "/proc/self/status" in
    let r = ref 0 in
    let finished = ref false in
    while not !finished do
      match input_line ic with
      | line when String.length line >= 6
                   && String.sub line 0 6 = "VmHWM:" ->
          (* a space in the format skips the tab/spaces after the colon *)
          Scanf.sscanf line "VmHWM: %d kB" (fun kb -> r := kb);
          finished := true
      | _ -> ()
      | exception End_of_file -> finished := true
    done;
    close_in ic;
    Some !r
  with _ -> None

(* Log entries not below the full heartbeat watermark: active or globally
   visible versions the safe policy must always retain. *)
let count_kept s =
  let full = hb_full s in
  List.length
    (List.filter (fun w -> vc_lt_bool w full = false) (state_log s))

(* Drive every replica's acknowledgement view to the global clock with a
   full mesh of heartbeats, so [fresh_bool] becomes true. *)
let converge s =
  let s = event_beat s Node0 Node1 in
  let s = event_beat s Node0 Node2 in
  let s = event_beat s Node1 Node0 in
  let s = event_beat s Node1 Node2 in
  let s = event_beat s Node2 Node0 in
  event_beat s Node2 Node1

let () =
  Printf.printf "Verified distributed-log model: 200k-event validation\n%!";

  (* ------------------------------------------------------------ *)
  (* Counterexample 1: relaxing the freshness gate alone.         *)
  (* ------------------------------------------------------------ *)
  let () =
    assert (fresh ce_state = false);
    let safe = event_gc_safe ce_state in
    assert (state_log safe = state_log ce_state);
    let buggy = event_gc_buggy ce_state ce_responders in
    assert (in_list ce_w2 (state_log ce_state));
    assert (not (in_list ce_w2 (state_log buggy)));
    Printf.printf
      "[ok] late heartbeat: safe policy blocks, relaxed policy deletes active \
       write\n%!"
  in

  (* ------------------------------------------------------------ *)
  (* Counterexample 2: omitting the snapshot pin.                 *)
  (* ------------------------------------------------------------ *)
  let () =
    let safe = event_gc_safe pin_omit_state in
    assert (in_list pin_omit_w1 (state_log safe));
    assert (reads_of safe pin_omit_pin = reads_of pin_omit_state pin_omit_pin);
    assert (removable pin_omit_w1 pin_omit_w4 = true);
    assert (vc_le_bool pin_omit_pin pin_omit_w1);
    Printf.printf
      "[ok] pin omission: protected history is kept; un-pinned watermark would \
       remove a read version\n%!"
  in

  (* ------------------------------------------------------------ *)
  (* 200k interleaved, converged events.                          *)
  (* ------------------------------------------------------------ *)
  let s = ref initial_state in
  let events_done = ref 0 in
  let gc_count = ref 0 in
  let gc_blocked = ref 0 in
  let read_checks = ref 0 in
  let active_violations = ref 0 in

  (* The 6 convergence heartbeats are themselves counted as events. *)
  let convergence_cost = 6 in
  (* A long-lived snapshot is re-pinned every round: it is open across every
     GC (so pin-protected reclamation is always exercised) while its lower
     bound advances, letting the safe GC keep the log bounded. *)
  (* Each round: random interleaving, then convergence, then a safe GC. *)
  while !events_done < total_events do
    (* 1. A burst of random cross-node activity.  Temporary snapshots opened
          here are all closed before the GC at the end of the round. *)
    let burst = 20 + (next_rand () mod 20) in
    let opened_here = ref 0 in
    for _ = 1 to burst do
      if !events_done >= total_events then ()
      else begin
        let kind = next_rand () mod 100 in
        incr events_done;
        s :=
          if kind < 65 then event_write !s (rand_node ())
          else if kind < 88 then
            let i = rand_node () in
            event_beat !s i (rand_other i)
          else if kind < 94 then begin
            incr opened_here; event_open !s (rand_node ())
          end
          else if !opened_here > 0 then begin
            decr opened_here; event_close !s
          end
          else event_write !s (rand_node ())
      end
    done;

    (* 2. Close every temporary snapshot from this round. *)
    while !opened_here > 0 do
      s := event_close !s;
      decr opened_here
    done;

    (* 2b. Freshness gate semantics: whenever the state is not fresh (a
          heartbeat is late), a safe GC must be a no-op on the log. *)
    if fresh !s = false then begin
      incr gc_blocked;
      let stale_attempt = event_gc_safe !s in
      if state_log stale_attempt <> state_log !s then begin
        Printf.printf "[FAIL] safe GC ran on a stale (not fresh) state\n%!";
        exit 1
      end
    end;

    (* 3. Pin a long-lived snapshot at the current clock before convergence;
          it stays open across the GC below and is rotated next round. *)
    s := event_open !s Node0;
    incr events_done;

    (* 2. Convergence: full heartbeat mesh opens the freshness gate. *)
    s := converge !s;
    events_done := !events_done + convergence_cost;

    (* 3. Snapshot read sets must be identical across the safe GC. *)
    let before_kept = count_kept !s in
    List.iter
      (fun p ->
        incr read_checks;
        let before = reads_of !s p in
        let after = reads_of (event_gc_safe !s) p in
        if before <> after then begin
          Printf.printf "[FAIL] read set changed for an open pin\n%!";
          exit 1
        end)
      (state_pins !s);

    (* 4. Apply the safe GC and confirm no active write was removed. *)
    s := event_gc_safe !s;
    incr gc_count;
    if count_kept !s <> before_kept then incr active_violations;

    (* 5. Rotate the long-lived snapshot: drop this round's pin so the next
          round re-pins at a newer clock, keeping the retention frontier
          advancing and the log bounded. *)
    s := event_close !s;
    incr events_done
  done;

  if !active_violations <> 0 then begin
    Printf.printf "[FAIL] %d active-write deletion(s) under safe GC\n%!"
      !active_violations;
    exit 1
  end;

  Printf.printf
    "[ok] %d events processed; %d safe GCs (%d blocked by the freshness gate); \
     %d snapshot read-set checks; final log=%d versions, %d open pins\n%!"
    !events_done !gc_count !gc_blocked !read_checks
    (List.length (state_log !s)) (List.length (state_pins !s));

  (* A final GC pass must still preserve every open snapshot. *)
  List.iter
    (fun p ->
      assert (reads_of !s p = reads_of (event_gc_safe !s) p))
    (state_pins !s);
  Printf.printf "[ok] final GC preserves all open snapshot read sets\n%!";

  (* The relaxed policy never blocks on freshness and can delete entries the
     safe policy retains. *)
  let relaxed = event_gc_buggy !s [Node0; Node1] in
  Printf.printf
    "[info] relaxed subset GC on final state: log %d -> %d versions\n%!"
    (List.length (state_log !s)) (List.length (state_log relaxed));

  (match read_vm_hwm_kb () with
  | Some kb ->
      Printf.printf "peak RSS (VmHWM): %d kB = %.2f MiB (limit 128 MiB)\n%!" kb
        (float kb /. 1024.0);
      if kb > 128 * 1024 then begin
        Printf.printf "[FAIL] memory budget exceeded\n%!";
        exit 1
      end
  | None -> Printf.printf "peak RSS: /proc unavailable, skipping check\n%!");

  Printf.printf "ALL CHECKS PASSED\n%!"
