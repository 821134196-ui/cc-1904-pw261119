(* model_support.mli : flat, heap-efficient implementation of the vector
   clock primitives named by the Coq [Extract Constant ...] directives in
   Extract.v.  The proof-side [VC] is [Node -> nat]; here it is a record of
   three machine ints, so structural equality works and no closures are
   allocated per clock. *)

type node = Node0 | Node1 | Node2

module V : sig
  type t = private { c0 : int; c1 : int; c2 : int }

  val make : int -> int -> int -> t
  val get  : t -> node -> int
  val upd  : t -> node -> int -> t

  val le_bool : t -> t -> bool
  val eq_bool : t -> t -> bool
  val max : t -> t -> t
  val min : t -> t -> t
end
