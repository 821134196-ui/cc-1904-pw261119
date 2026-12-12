(*-*- mode: coq; coq-prog-args: ("-w" "-deprecated") -*- *)

(** Extract.v : extraction of the verified model to executable OCaml.

    The proof keeps vector clocks as functional maps [Node -> nat] because
    pointwise reasoning is then trivial.  At extraction time we map the
    datatypes onto flat, heap-efficient OCaml representations:

      - [nat]  -> OCaml [int]   (boxed only once, machine arithmetic)
      - [Node] -> a three-case enumerated type (one word, no closures)
      - [VC]   -> a flat record of three ints rather than a closure

    The extracted program is bytecode-compiled and run under [ocamlrun]
    (the environment has no native toolchain). *)

Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Require Import Model.

(** Booleans and lists already map to the native OCaml representations via
    ExtrOcamlBasic.  Keep [nat] as [int]: counters reach 200k, far inside the
    range of OCaml tagged integers, so this is exact for the validation run. *)

(** Extract the three-node universe to a compact enumerated sum type.
    Only the type/constructors are remapped; the recursor (used by
    [node_eq_dec]) is left to Coq's default match-based extraction. *)
Extract Inductive Node => "node" ["Node0" "Node1" "Node2"].

(** Flat, heap-efficient vector clock.  In the proofs [VC] is a function
    [Node -> nat]; at extraction time we map the type and every primitive
    that touches it onto a three-int record implemented in Model_support,
    so extracted VCs support structural equality and allocate no closures. *)
Extract Constant VC        => "V.t".
Extract Constant vc_get    => "V.get".
Extract Constant vc_upd    => "V.upd".
Extract Constant vc_le_bool  => "V.le_bool".
Extract Constant vc_eq_bool  => "V.eq_bool".
Extract Constant vc_max    => "V.max".
Extract Constant vc_min    => "V.min".
Extract Constant mkvc      => "V.make".

(** Extraction entry points used by the external driver. *)
Definition initial_state : State :=
  mkState (fun _ => zero_vc) (fun _ => zero_vc) nil nil.

Definition event_write (s : State) (i : Node) : State := do_write s i.
Definition event_beat  (s : State) (i j : Node) : State := do_beat s i j.
Definition event_open  (s : State) (i : Node) : State := do_open s i.
Definition event_close (s : State) : State := do_close s.
Definition event_gc_safe (s : State) : State := gc_safe s.
Definition event_gc_buggy (s : State) (obs : list Node) : State :=
  gc_buggy s obs.

Definition state_log  (s : State) : list VC := log s.
Definition state_pins (s : State) : list VC := pins s.
Definition reads_of   (s : State) (p : VC) : list VC := read_set s p.
Definition fresh      (s : State) : bool := fresh_bool s.

(** One deterministic interleave step, mirroring the verified [step]. *)
Definition apply_event (s : State) (e : Event) : State := step s e.

(** The two counterexample witnesses, exported for the driver assertion. *)
Definition ce_state : State := Counterexample.s_bug.
Definition ce_responders : list Node := Counterexample.responders.
Definition ce_w2 : VC := Counterexample.w2.

Definition pin_omit_state : State := PinOmission.s_pin.
Definition pin_omit_pin : VC := PinOmission.p.
Definition pin_omit_w1 : VC := PinOmission.w1.
Definition pin_omit_w4 : VC := PinOmission.w4.

Extraction "extracted/verified_model.ml"
  initial_state
  event_write event_beat event_open event_close
  event_gc_safe event_gc_buggy
  state_log state_pins reads_of fresh apply_event
  ce_state ce_responders ce_w2
  pin_omit_state pin_omit_pin pin_omit_w1 pin_omit_w4
  mkvc N0 N1 N2 node_eq_dec.
