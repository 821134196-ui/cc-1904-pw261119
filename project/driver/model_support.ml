(* model_support.ml *)

type node = Node0 | Node1 | Node2

module V = struct
  type t = { c0 : int; c1 : int; c2 : int }

  let make c0 c1 c2 = { c0; c1; c2 }

  let get v = function
    | Node0 -> v.c0
    | Node1 -> v.c1
    | Node2 -> v.c2

  let upd v i x =
    match i with
    | Node0 -> { v with c0 = x }
    | Node1 -> { v with c1 = x }
    | Node2 -> { v with c2 = x }

  let le_bool a b = a.c0 <= b.c0 && a.c1 <= b.c1 && a.c2 <= b.c2
  let eq_bool a b = a.c0 = b.c0 && a.c1 = b.c1 && a.c2 = b.c2

  let max a b =
    { c0 = Stdlib.max a.c0 b.c0
    ; c1 = Stdlib.max a.c1 b.c1
    ; c2 = Stdlib.max a.c2 b.c2 }

  let min a b =
    { c0 = Stdlib.min a.c0 b.c0
    ; c1 = Stdlib.min a.c1 b.c1
    ; c2 = Stdlib.min a.c2 b.c2 }
end
