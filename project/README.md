# Verified safe log pruning for a three-replica distributed store

A complete Coq development modelling three replicas that maintain vector
clocks, exchange periodic heartbeats, compute a safe log-pruning watermark
from the minimum prefix every node has acknowledged, and pin an earlier
version lower bound for every active long-transaction snapshot.  The model,
its safety theorems, two failure-mode counterexamples, and an executable
OCaml validation of 200,000 interleaved events are all included.

## The failure modes being ruled out

1. **Late heartbeat.** A node's heartbeat is delayed, so its acknowledgement
   view lags the global clock.  A watermark taken over only the responding
   replicas can advance past a write that is still active (not fully
   acknowledged) and delete it.
2. **Snapshot pin omitted.** A long transaction holds a snapshot pinned at an
   earlier clock.  If the pin is left out of the watermark computation,
   reclamation deletes a history version the open snapshot still reads.

## Model (`coq/`)

* `Base.v` — the finite three-node universe `Node`, vector clocks as total
  maps `Node -> nat`, componentwise order/equality/strict order with boolean
  decision procedures, join/meet, list meet, and the order theory used
  throughout.
* `Model.v` — the system.
  * `State` records each replica's clock, its acknowledgement view, the
    retained write log, and the active snapshot pins.
  * Events: local write, heartbeat merge, snapshot open, snapshot close,
    **safe** GC, and **relaxed** GC.
  * `hb_full` is the componentwise meet of all acknowledgement views — the
    minimum prefix every node confirmed.
  * `fresh_bool` is the heartbeat-delay gate: every acknowledgement view must
    equal the current global clock.
  * `snap_floor` is the meet of all active pins; `effective s h = min(h,
    snap_floor)` is the watermark actually used, so an active snapshot can
    only ever lower, never raise, the reclaim frontier.
  * A version `w` is reclaimed only when `vc_lt w L` (strictly below the
    watermark); a snapshot pinned at `p` reads exactly the versions with
    `vc_le p w`.
  * `gc_safe` no-ops while the freshness gate is closed; `gc_buggy` ignores
    the gate and takes the meet over an arbitrary responder subset.

### Main theorems (all machine-checked, `coqc Model.v`)

* `gc_safe_keeps_read_set` — for every active pin, the readable version set
  is identical before and after a safe GC.  This is the direct statement that
  reclamation never deletes history an open snapshot can read.
* `trace_reads_not_lost` — trace-level strengthening: along any event stream
  using only the safe policy and never closing a snapshot, every version
  readable when the snapshot opened stays readable afterwards.
* `gc_safe_blocked_when_stale` — when a heartbeat is late (`fresh_bool =
  false`) the safe policy performs no reclamation at all.
* `active_write_not_removable` — a write not below the full heartbeat
  watermark (an active/unacknowledged write) can never be marked removable.
* `step_preserves_inv` and the per-event `*_preserves_inv` lemmas — the
  inductive invariant (acknowledgement views bounded by the global clock,
  every log/pin entry bounded by the global clock) holds for every event.

### Counterexamples (reflexively checked inside Coq)

* `Module Counterexample` — replica N2 is partitioned after acknowledging
  clock `(1,0,0)` while N0/N1 converge at `(2,1,0)`, and N0's write
  `w2=(2,0,0)` is still active.
  * `freshness_fails`, `safe_policy_blocks` — the gate detects the late
    heartbeat and the safe policy keeps the whole log.
  * `watermarks` — the relaxed (two-responder) watermark is `(2,1,0)` while
    the honest full watermark is only `(1,0,0)`.
  * `relaxed_removes_w2`, `policies_diverge` — relaxing **only** the
    heartbeat-delay check makes the relaxed policy delete the active write.
* `Module PinOmission` — an open snapshot pinned at `(1,0,0)` still reads
  `w1=(1,0,0)`; the correct effective watermark keeps it, whereas a watermark
  that omits the pin (`(2,1,0)`) marks it removable
  (`omission_deletes_read_version`).

## Extraction and executable validation (`driver/`)

* `coq/Extract.v` extracts the model to OCaml.  `nat` maps to machine `int`,
  and the vector-clock function is remapped (via `Extract Constant`) onto a
  flat three-int record in `driver/model_support.ml`, so clocks support
  structural equality and allocate no per-clock closures.
* `driver/driver.ml` drives **200,000 deterministically generated** events in
  converged rounds (random cross-node writes/heartbeats and snapshots, a full
  heartbeat mesh that opens the freshness gate, then a safe GC).  It asserts,
  on the actual extracted code:
  * every open snapshot's read set is unchanged by every safe GC;
  * no active write is removed by the freshness-gated policy;
  * every stale-state safe GC is blocked;
  * both Coq counterexamples fire exactly as proved.
* The environment has no native OCaml toolchain, so the program is
  bytecode-compiled and run under `ocamlrun`.

### Build and run

```sh
cd driver
./build.sh   # coqc Base/Model/Extract, then ocamlc bytecode
./run.sh     # ocamlrun build/validate.byte
```

### Measured result

```
[ok] 200008 events processed; 5317 safe GCs (5314 blocked by the freshness
     gate); 5317 snapshot read-set checks; final log=10 versions, 0 open pins
[ok] final GC preserves all open snapshot read sets
peak RSS (VmHWM): ~52 MiB (limit 128 MiB)
ALL CHECKS PASSED
```

The flat VC representation and the fact that safe GC keeps the retained log
bounded (the final log holds 10 versions after 200k events) keep peak
resident memory around 52 MiB, comfortably below the 128 MiB budget.  The
run is fully deterministic (a fixed-seed LCG) and takes well under a second.

## Toolchain

Coq 8.16.1 and OCaml 4.13.1 are installed root-less under `../tools/local`;
`../env.sh` puts them on `PATH` and sets the OCaml library variables.  Source
that was downloaded to build the toolchain lives under `../tools`, separate
from this project's code.
