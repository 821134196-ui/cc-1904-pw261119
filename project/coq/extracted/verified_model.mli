
val negb : bool -> bool



module Nat :
 sig
 end

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val node_eq_dec : node -> node -> bool

type vC = V.t

val vc_upd : vC -> node -> int -> vC

val vc_le_bool : vC -> vC -> bool

val vc_eq_bool : vC -> vC -> bool

val vc_lt_bool : vC -> vC -> bool

val vc_max : vC -> vC -> vC

val vc_min : vC -> vC -> vC

val vc_min_list : vC list -> vC option

val mkvc : int -> int -> int -> vC

val nodes : node list

type state = { clocks : (node -> vC); acks : (node -> vC); log : vC list;
               pins : vC list }

val global_clock : state -> vC

type event =
| EWrite of node
| EBeat of node * node
| EOpen of node
| EClose
| EGCSafe
| EGCBuggy of node list

val set_clock : state -> node -> vC -> state

val set_acks : state -> node -> vC -> state

val do_write : state -> node -> state

val do_beat : state -> node -> node -> state

val do_open : state -> node -> state

val do_close : state -> state

val zero_vc : vC

val ack_meet : state -> node list -> vC

val hb_full : state -> vC

val fresh_bool : state -> bool

val snap_floor : state -> vC option

val effective : state -> vC -> vC

val removable : vC -> vC -> bool

val gc_safe : state -> state

val gc_buggy : state -> node list -> state

val step : state -> event -> state

val read_set : state -> vC -> vC list

module Counterexample :
 sig
  val c1 : vC

  val w2 : vC

  val w3 : vC

  val s_bug : state

  val responders : node list
 end

module PinOmission :
 sig
  val p : vC

  val w1 : vC

  val w4 : vC

  val s_pin : state
 end

val initial_state : state

val event_write : state -> node -> state

val event_beat : state -> node -> node -> state

val event_open : state -> node -> state

val event_close : state -> state

val event_gc_safe : state -> state

val event_gc_buggy : state -> node list -> state

val state_log : state -> vC list

val state_pins : state -> vC list

val reads_of : state -> vC -> vC list

val fresh : state -> bool

val apply_event : state -> event -> state

val ce_state : state

val ce_responders : node list

val ce_w2 : vC

val pin_omit_state : state

val pin_omit_pin : vC

val pin_omit_w1 : vC

val pin_omit_w4 : vC
