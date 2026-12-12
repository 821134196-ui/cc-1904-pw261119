(* -*- mode: coq; coq-prog-args: ("-w" "-deprecated") -*- *)

(** Base.v : finite 3-node universe, vector clocks, and their order theory.

    A vector clock is a total map [Node -> nat].  We keep it functional in the
    proofs (pointwise reasoning is then trivial) and switch to a flat record
    only at extraction time (see Extract.v). *)

Require Import Arith Lia List Bool.
Import ListNotations.

(** Three replica nodes. *)
Inductive Node : Type := N0 | N1 | N2.

Definition node_eq_dec : forall (a b : Node), {a = b} + {a <> b}.
Proof. decide equality. Defined.

Lemma node_cases : forall (i : Node), i = N0 \/ i = N1 \/ i = N2.
Proof. intro i; destruct i; auto. Qed.

(** A vector clock: component per node. *)
Definition VC : Type := Node -> nat.

Definition vc_get (v : VC) (i : Node) : nat := v i.

Definition vc_upd (v : VC) (i : Node) (x : nat) : VC :=
  fun j => if node_eq_dec j i then x else v j.

Lemma vc_upd_same : forall v i x, vc_upd v i x i = x.
Proof. intros; unfold vc_upd; destruct (node_eq_dec i i); tauto. Qed.

Lemma vc_upd_other : forall v i j x, j <> i -> vc_upd v i x j = v j.
Proof. intros; unfold vc_upd; destruct (node_eq_dec j i); tauto. Qed.

(** Componentwise order and equality. *)
Definition vc_le (a b : VC) : Prop := forall i, a i <= b i.
Definition vc_eq (a b : VC) : Prop := forall i, a i = b i.

Definition vc_le_bool (a b : VC) : bool :=
  Nat.leb (a N0) (b N0) && Nat.leb (a N1) (b N1) && Nat.leb (a N2) (b N2).

Lemma vc_le_bool_iff : forall a b, vc_le_bool a b = true <-> vc_le a b.
Proof.
  intros; split; intro H.
  - unfold vc_le_bool in H.
    apply (andb_true_iff _ _) in H; destruct H as [H01 H2].
    apply (andb_true_iff _ _) in H01; destruct H01 as [H0 H1].
    apply Nat.leb_le in H0, H1, H2.
    intros i. destruct (node_cases i) as [E|[E|E]]; subst; auto.
  - unfold vc_le_bool. apply andb_true_intro; split; [apply andb_true_intro; split|];
      apply Nat.leb_le; apply H.
Qed.

Definition vc_eq_bool (a b : VC) : bool :=
  Nat.eqb (a N0) (b N0) && Nat.eqb (a N1) (b N1) && Nat.eqb (a N2) (b N2).

Lemma vc_eq_bool_iff : forall a b, vc_eq_bool a b = true <-> vc_eq a b.
Proof.
  intros; split; intro H.
  - unfold vc_eq_bool in H.
    apply (andb_true_iff _ _) in H; destruct H as [H01 H2].
    apply (andb_true_iff _ _) in H01; destruct H01 as [H0 H1].
    apply Nat.eqb_eq in H0, H1, H2.
    intros i. destruct (node_cases i) as [E|[E|E]]; subst; auto.
  - unfold vc_eq_bool. apply andb_true_intro; split; [apply andb_true_intro; split|];
      apply Nat.eqb_eq; apply H.
Qed.

(** Strict componentwise order: a <# b  <=>  a <= b /\ a <> b. *)
Definition vc_lt (a b : VC) : Prop := vc_le a b /\ ~ vc_eq a b.

Definition vc_lt_bool (a b : VC) : bool :=
  vc_le_bool a b && negb (vc_eq_bool a b).

Lemma vc_lt_bool_iff : forall a b, vc_lt_bool a b = true <-> vc_lt a b.
Proof.
  intros a b. unfold vc_lt_bool, vc_lt. split.
  - intro H. apply (andb_true_iff _ _) in H; destruct H as [Hle Hne].
    apply vc_le_bool_iff in Hle.
    split; [exact Hle|].
    intro E. apply vc_eq_bool_iff in E. rewrite E in Hne. discriminate.
  - intros [Hle Hne]. apply andb_true_iff; split.
    + apply vc_le_bool_iff; exact Hle.
    + destruct (vc_eq_bool a b) eqn:E; simpl.
      * exfalso. apply Hne. apply vc_eq_bool_iff. exact E.
      * reflexivity.
Qed.

(** Componentwise join and meet. *)
Definition vc_max (a b : VC) : VC := fun i => max (a i) (b i).
Definition vc_min (a b : VC) : VC := fun i => min (a i) (b i).

Lemma vc_le_max_l : forall a b, vc_le a (vc_max a b).
Proof. intros; intro i; apply Nat.le_max_l. Qed.
Lemma vc_le_max_r : forall a b, vc_le b (vc_max a b).
Proof. intros; intro i; apply Nat.le_max_r. Qed.
Lemma vc_min_le_l : forall a b, vc_le (vc_min a b) a.
Proof. intros; intro i; apply Nat.le_min_l. Qed.
Lemma vc_min_le_r : forall a b, vc_le (vc_min a b) b.
Proof. intros; intro i; apply Nat.le_min_r. Qed.

Lemma vc_le_refl : forall a, vc_le a a. Proof. intros a i; apply Nat.le_refl. Qed.
Lemma vc_le_trans : forall a b c, vc_le a b -> vc_le b c -> vc_le a c.
Proof. intros a b c H1 H2 i; apply Nat.le_trans with (b i); auto. Qed.
Lemma vc_le_antisym : forall a b, vc_le a b -> vc_le b a -> vc_eq a b.
Proof. intros a b H1 H2 i; apply Nat.le_antisymm; auto. Qed.

Lemma vc_max_le : forall a b c, vc_le a c -> vc_le b c -> vc_le (vc_max a b) c.
Proof. intros a b c H1 H2 i; apply Nat.max_lub; auto. Qed.
Lemma vc_le_min : forall a b c, vc_le c a -> vc_le c b -> vc_le c (vc_min a b).
Proof. intros a b c H1 H2 i; apply Nat.min_glb; auto. Qed.

(** [vc_min_list] : meet of a list of clocks; the option is [None] on empty. *)
Fixpoint vc_min_list (xs : list VC) : option VC :=
  match xs with
  | [] => None
  | v :: rest => Some (match vc_min_list rest with
                       | None => v
                       | Some m => vc_min v m
                       end)
  end.

Lemma vc_min_list_none : forall xs, vc_min_list xs = None <-> xs = [].
Proof. induction xs; simpl; split; intros; auto; congruence. Qed.

Lemma forall_in : forall {A : Type} (P : A -> Prop) (l : list A),
    Forall P l -> forall x, In x l -> P x.
Proof. intros A P l H x Hx. exact (proj1 (Forall_forall P l) H x Hx). Qed.

Lemma vc_min_list_spec : forall xs b,
    vc_min_list xs = Some b ->
    (Forall (fun v => vc_le b v) xs) /\
    (forall c, Forall (fun v => vc_le c v) xs -> vc_le c b).
Proof.
  induction xs as [|v xs IH]; intros b H.
  - inversion H.
  - simpl in H. destruct (vc_min_list xs) as [m|] eqn:E.
    + assert (A : Forall (fun x => vc_le m x) xs /\
                      (forall c, Forall (fun v => vc_le c v) xs -> vc_le c m)).
      { apply (IH m); exact eq_refl. }
      destruct A as [A1 A2].
      injection H as Hb; rewrite <- Hb. split.
      * constructor. apply vc_min_le_l.
        apply Forall_impl with (P := fun x => vc_le m x); [|exact A1].
        intros x Hx. exact (vc_le_trans _ _ _ (vc_min_le_r _ _) Hx).
      * intros c Hc. inversion Hc; subst. apply vc_le_min; auto.
    + apply vc_min_list_none in E; subst xs.
      injection H as Hb; rewrite <- Hb. split.
      * constructor. apply vc_le_refl. constructor.
      * intros c Hc. inversion Hc; subst. exact H1.
Qed.
