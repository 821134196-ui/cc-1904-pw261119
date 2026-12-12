
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true



module Nat =
 struct
 end

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val node_eq_dec : node -> node -> bool **)

let node_eq_dec a b =
  match a with
  | Node0 -> (match b with
              | Node0 -> true
              | _ -> false)
  | Node1 -> (match b with
              | Node1 -> true
              | _ -> false)
  | Node2 -> (match b with
              | Node2 -> true
              | _ -> false)

type vC = V.t

(** val vc_upd : vC -> node -> int -> vC **)

let vc_upd = V.upd

(** val vc_le_bool : vC -> vC -> bool **)

let vc_le_bool = V.le_bool

(** val vc_eq_bool : vC -> vC -> bool **)

let vc_eq_bool = V.eq_bool

(** val vc_lt_bool : vC -> vC -> bool **)

let vc_lt_bool a b =
  (&&) (vc_le_bool a b) (negb (vc_eq_bool a b))

(** val vc_max : vC -> vC -> vC **)

let vc_max = V.max

(** val vc_min : vC -> vC -> vC **)

let vc_min = V.min

(** val vc_min_list : vC list -> vC option **)

let rec vc_min_list = function
| [] -> None
| v :: rest ->
  Some (match vc_min_list rest with
        | Some m -> vc_min v m
        | None -> v)

(** val mkvc : int -> int -> int -> vC **)

let mkvc = V.make

(** val nodes : node list **)

let nodes =
  Node0 :: (Node1 :: (Node2 :: []))

type state = { clocks : (node -> vC); acks : (node -> vC); log : vC list;
               pins : vC list }

(** val global_clock : state -> vC **)

let global_clock s =
  vc_max (s.clocks Node0) (vc_max (s.clocks Node1) (s.clocks Node2))

type event =
| EWrite of node
| EBeat of node * node
| EOpen of node
| EClose
| EGCSafe
| EGCBuggy of node list

(** val set_clock : state -> node -> vC -> state **)

let set_clock s i v =
  { clocks = (fun k -> if node_eq_dec k i then v else s.clocks k); acks =
    s.acks; log = s.log; pins = s.pins }

(** val set_acks : state -> node -> vC -> state **)

let set_acks s i v =
  { clocks = s.clocks; acks = (fun k ->
    if node_eq_dec k i then v else s.acks k); log = s.log; pins = s.pins }

(** val do_write : state -> node -> state **)

let do_write s i =
  let c = vc_upd (s.clocks i) i (Stdlib.Int.succ (s.clocks i i)) in
  let s1 = set_clock s i c in
  let s2 = set_acks s1 i (vc_max (s.acks i) c) in
  { clocks = s2.clocks; acks = s2.acks; log = (c :: s2.log); pins = s2.pins }

(** val do_beat : state -> node -> node -> state **)

let do_beat s i j =
  let m = vc_max (s.clocks i) (s.clocks j) in
  let s1 = set_clock s i m in set_acks s1 i (vc_max (s.acks i) (s.clocks j))

(** val do_open : state -> node -> state **)

let do_open s i =
  { clocks = s.clocks; acks = s.acks; log = s.log; pins =
    ((s.clocks i) :: s.pins) }

(** val do_close : state -> state **)

let do_close s =
  { clocks = s.clocks; acks = s.acks; log = s.log; pins =
    (match s.pins with
     | [] -> []
     | _ :: rest -> rest) }

(** val zero_vc : vC **)

let zero_vc =
  mkvc 0 0 0

(** val ack_meet : state -> node list -> vC **)

let rec ack_meet s = function
| [] -> zero_vc
| i :: rest ->
  (match rest with
   | [] -> s.acks i
   | _ :: _ -> vc_min (s.acks i) (ack_meet s rest))

(** val hb_full : state -> vC **)

let hb_full s =
  ack_meet s nodes

(** val fresh_bool : state -> bool **)

let fresh_bool s =
  let g = global_clock s in forallb (fun i -> vc_eq_bool (s.acks i) g) nodes

(** val snap_floor : state -> vC option **)

let snap_floor s =
  vc_min_list s.pins

(** val effective : state -> vC -> vC **)

let effective s h =
  match snap_floor s with
  | Some p0 -> vc_min h p0
  | None -> h

(** val removable : vC -> vC -> bool **)

let removable =
  vc_lt_bool

(** val gc_safe : state -> state **)

let gc_safe s =
  if fresh_bool s
  then let l = effective s (hb_full s) in
       { clocks = s.clocks; acks = s.acks; log =
       (filter (fun w -> negb (removable w l)) s.log); pins = s.pins }
  else s

(** val gc_buggy : state -> node list -> state **)

let gc_buggy s responders0 =
  let l = effective s (ack_meet s responders0) in
  { clocks = s.clocks; acks = s.acks; log =
  (filter (fun w -> negb (removable w l)) s.log); pins = s.pins }

(** val step : state -> event -> state **)

let step s = function
| EWrite i -> do_write s i
| EBeat (i, j) -> do_beat s i j
| EOpen i -> do_open s i
| EClose -> do_close s
| EGCSafe -> gc_safe s
| EGCBuggy obs -> gc_buggy s obs

(** val read_set : state -> vC -> vC list **)

let read_set s p0 =
  filter (fun w -> vc_le_bool p0 w) s.log

module Counterexample =
 struct
  (** val c1 : vC **)

  let c1 =
    mkvc (Stdlib.Int.succ 0) 0 0

  (** val w2 : vC **)

  let w2 =
    mkvc (Stdlib.Int.succ (Stdlib.Int.succ 0)) 0 0

  (** val w3 : vC **)

  let w3 =
    mkvc (Stdlib.Int.succ (Stdlib.Int.succ 0)) (Stdlib.Int.succ 0) 0

  (** val s_bug : state **)

  let s_bug =
    { clocks = (fun i -> match i with
                         | Node2 -> c1
                         | _ -> w3); acks = (fun i ->
      match i with
      | Node2 -> c1
      | _ -> w3); log = (w3 :: (w2 :: (c1 :: []))); pins = [] }

  (** val responders : node list **)

  let responders =
    Node0 :: (Node1 :: [])
 end

module PinOmission =
 struct
  (** val p : vC **)

  let p =
    mkvc (Stdlib.Int.succ 0) 0 0

  (** val w1 : vC **)

  let w1 =
    mkvc (Stdlib.Int.succ 0) 0 0

  (** val w4 : vC **)

  let w4 =
    mkvc (Stdlib.Int.succ (Stdlib.Int.succ 0)) (Stdlib.Int.succ 0) 0

  (** val s_pin : state **)

  let s_pin =
    { clocks = (fun _ -> w4); acks = (fun _ -> w4); log = (w4 :: (w1 :: []));
      pins = (p :: []) }
 end

(** val initial_state : state **)

let initial_state =
  { clocks = (fun _ -> zero_vc); acks = (fun _ -> zero_vc); log = []; pins =
    [] }

(** val event_write : state -> node -> state **)

let event_write =
  do_write

(** val event_beat : state -> node -> node -> state **)

let event_beat =
  do_beat

(** val event_open : state -> node -> state **)

let event_open =
  do_open

(** val event_close : state -> state **)

let event_close =
  do_close

(** val event_gc_safe : state -> state **)

let event_gc_safe =
  gc_safe

(** val event_gc_buggy : state -> node list -> state **)

let event_gc_buggy =
  gc_buggy

(** val state_log : state -> vC list **)

let state_log s =
  s.log

(** val state_pins : state -> vC list **)

let state_pins s =
  s.pins

(** val reads_of : state -> vC -> vC list **)

let reads_of =
  read_set

(** val fresh : state -> bool **)

let fresh =
  fresh_bool

(** val apply_event : state -> event -> state **)

let apply_event =
  step

(** val ce_state : state **)

let ce_state =
  Counterexample.s_bug

(** val ce_responders : node list **)

let ce_responders =
  Counterexample.responders

(** val ce_w2 : vC **)

let ce_w2 =
  Counterexample.w2

(** val pin_omit_state : state **)

let pin_omit_state =
  PinOmission.s_pin

(** val pin_omit_pin : vC **)

let pin_omit_pin =
  PinOmission.p

(** val pin_omit_w1 : vC **)

let pin_omit_w1 =
  PinOmission.w1

(** val pin_omit_w4 : vC **)

let pin_omit_w4 =
  PinOmission.w4
