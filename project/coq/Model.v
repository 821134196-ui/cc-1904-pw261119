(* -*- mode: coq; coq-prog-args: ("-w" "-deprecated") -*- *)

(** Model.v : three replicas with vector clocks, heartbeat acknowledgement,
    snapshot pinning and log reclamation.

    Reading convention.  An active snapshot/long transaction carries the
    vector clock [p] it started at: its pinned *lower bound*.  The versions it
    may still read are exactly those whose clock is not strictly older than
    [p], i.e. [vc_le p w] (the standard vector-clock context-descendant rule
    used for vclock pruning).  The global retention frontier is the component-
    wise meet [P] of all active pins: a version below [P] is older than every
    active context and belongs to no snapshot.

    Two reclamation policies share the same state; only the heartbeat-delay
    gate differs:
      - safe   : a GC round runs only when every heartbeat is fresh
                 (every replica has acknowledged the current global clock);
      - relaxed: the freshness gate is dropped and the watermark is taken over
                 the responding replicas only. *)

Require Import Arith Lia List Bool FunctionalExtensionality.
Import ListNotations.
Require Export Base.

(** Build a vector clock from its three components. *)
Definition mkvc (a b c : nat) : VC :=
  fun i => match i with N0 => a | N1 => b | N2 => c end.

Lemma mkvc_le : forall a b c a' b' c',
    a <= a' -> b <= b' -> c <= c' -> vc_le (mkvc a b c) (mkvc a' b' c').
Proof. intros; intro i; destruct i; auto. Qed.

(** All three nodes, as a list. *)
Definition nodes : list Node := [N0; N1; N2].

(** Distributed system state. *)
Record State : Type := mkState {
  clocks : Node -> VC;   (** current clock of each replica *)
  acks   : Node -> VC;   (** [acks i j]: latest [j]-clock acknowledged by [i] *)
  log    : list VC;      (** retained write versions *)
  pins   : list VC       (** active snapshot lower bounds (head = newest) *)
}.

(** Global clock: componentwise join of all replica clocks. *)
Definition global_clock (s : State) : VC :=
  vc_max (clocks s N0) (vc_max (clocks s N1) (clocks s N2)).

(** Events of the interleaved stream. *)
Inductive Event : Type :=
  | EWrite (i : Node)                 (** local write at [i] *)
  | EBeat  (i j : Node)               (** timely heartbeat: [i] receives [j] *)
  | EOpen  (i : Node)                 (** open a snapshot pinned at [clocks i] *)
  | EClose                            (** close the newest snapshot *)
  | EGCSafe                           (** reclamation with freshness gate *)
  | EGCBuggy (responders : list Node) (** relaxed reclamation, subset view *)
.

(** Pointwise clock update for one node. *)
Definition set_clock (s : State) (i : Node) (v : VC) : State :=
  {| clocks := fun k => if node_eq_dec k i then v else clocks s k;
     acks := acks s; log := log s; pins := pins s |}.

Definition set_acks (s : State) (i : Node) (v : VC) : State :=
  {| clocks := clocks s;
     acks := fun k => if node_eq_dec k i then v else acks s k;
     log := log s; pins := pins s |}.

(** Local write: bump the own component, self-acknowledge, append version. *)
Definition do_write (s : State) (i : Node) : State :=
  let c  := vc_upd (clocks s i) i (S (clocks s i i)) in
  let s1 := set_clock s i c in
  let s2 := set_acks s1 i (vc_max (acks s i) c) in
  {| clocks := clocks s2; acks := acks s2;
     log := c :: log s2; pins := pins s2 |}.

(** Field characterisation of a write. *)
Lemma write_clock : forall s i k,
    clocks (do_write s i) k =
    if node_eq_dec k i then vc_upd (clocks s i) i (S (clocks s i i)) else clocks s k.
Proof. intros; reflexivity. Qed.

Lemma write_acks : forall s i k,
    acks (do_write s i) k =
    if node_eq_dec k i
    then vc_max (acks s i) (vc_upd (clocks s i) i (S (clocks s i i)))
    else acks s k.
Proof. intros; reflexivity. Qed.

Lemma write_log : forall s i,
    log (do_write s i) =
    vc_upd (clocks s i) i (S (clocks s i i)) :: log s.
Proof. intros; reflexivity. Qed.

Lemma write_pins : forall s i, pins (do_write s i) = pins s.
Proof. intros; reflexivity. Qed.

Lemma write_clock_same : forall s i,
    clocks (do_write s i) i = vc_upd (clocks s i) i (S (clocks s i i)).
Proof.
  intros. rewrite write_clock.
  destruct (node_eq_dec i i); [reflexivity|contradiction].
Qed.

Lemma write_clock_other : forall s i k, k <> i ->
    clocks (do_write s i) k = clocks s k.
Proof.
  intros s i k Hk. rewrite write_clock.
  destruct (node_eq_dec k i); [contradiction|reflexivity].
Qed.

Lemma write_clock_other_comp : forall s i k z, k <> i ->
    clocks (do_write s i) k z = clocks s k z.
Proof. intros s i k z Hk. rewrite write_clock_other; auto. Qed.

Lemma write_new_clock_is_local : forall s i,
    vc_le (vc_upd (clocks s i) i (S (clocks s i i))) (clocks (do_write s i) i).
Proof.
  intros s i. rewrite <- (write_clock_same s i). apply vc_le_refl.
Qed.

Lemma write_acks_same : forall s i,
    acks (do_write s i) i =
    vc_max (acks s i) (vc_upd (clocks s i) i (S (clocks s i i))).
Proof.
  intros. rewrite write_acks.
  destruct (node_eq_dec i i); [reflexivity|contradiction].
Qed.

Lemma write_acks_other : forall s i k, k <> i -> acks (do_write s i) k = acks s k.
Proof.
  intros s i k Hk. rewrite write_acks.
  destruct (node_eq_dec k i); [contradiction|reflexivity].
Qed.

(** Timely heartbeat: [i] merges [j]'s clock into its own clock and ack view. *)
Definition do_beat (s : State) (i j : Node) : State :=
  let m  := vc_max (clocks s i) (clocks s j) in
  let s1 := set_clock s i m in
  set_acks s1 i (vc_max (acks s i) (clocks s j)).

Definition do_open (s : State) (i : Node) : State :=
  {| clocks := clocks s; acks := acks s;
     log := log s; pins := clocks s i :: pins s |}.

Definition do_close (s : State) : State :=
  {| clocks := clocks s; acks := acks s;
     log := log s; pins := match pins s with [] => [] | _ :: rest => rest end |}.

(** Meet of the ack vectors of a list of observers (zero vector on empty). *)
Definition zero_vc : VC := mkvc 0 0 0.

Fixpoint ack_meet (s : State) (obs : list Node) : VC :=
  match obs with
  | [] => zero_vc
  | [i] => acks s i
  | i :: rest => vc_min (acks s i) (ack_meet s rest)
  end.

(** Full heartbeat watermark: every replica must confirm every component. *)
Definition hb_full (s : State) : VC := ack_meet s nodes.

(** Freshness: every observer's ack view equals the current global clock. *)
Definition fresh_bool (s : State) : bool :=
  let G := global_clock s in
  forallb (fun i => vc_eq_bool (acks s i) G) nodes.

(** Snapshot retention frontier: meet of all active pins ([None] if none). *)
Definition snap_floor (s : State) : option VC := vc_min_list (pins s).

(** Effective reclaim watermark below a heartbeat bound [h]. *)
Definition effective (s : State) (h : VC) : VC :=
  match snap_floor s with
  | None => h
  | Some p => vc_min h p
  end.

(** A version is reclaimable below watermark [L] only when strictly older. *)
Definition removable (w L : VC) : bool := vc_lt_bool w L.

(** Safe GC: freshness gate closed => no deletion at all. *)
Definition gc_safe (s : State) : State :=
  if fresh_bool s
  then let L := effective s (hb_full s) in
       {| clocks := clocks s; acks := acks s;
          log := filter (fun w => negb (removable w L)) (log s);
          pins := pins s |}
  else s.

(** Relaxed GC: ignore late heartbeats, min over responding replicas only. *)
Definition gc_buggy (s : State) (responders : list Node) : State :=
  let L := effective s (ack_meet s responders) in
  {| clocks := clocks s; acks := acks s;
     log := filter (fun w => negb (removable w L)) (log s);
     pins := pins s |}.

(** Single event step. *)
Definition step (s : State) (e : Event) : State :=
  match e with
  | EWrite i => do_write s i
  | EBeat i j => do_beat s i j
  | EOpen i => do_open s i
  | EClose => do_close s
  | EGCSafe => gc_safe s
  | EGCBuggy obs => gc_buggy s obs
  end.

Fixpoint run (s : State) (es : list Event) : State :=
  match es with [] => s | e :: rest => run (step s e) rest end.

(** Readable versions of a snapshot pinned at [p]: clocks not older than [p]. *)
Definition read_set (s : State) (p : VC) : list VC :=
  filter (fun w => vc_le_bool p w) (log s).

(* ================================================================= *)
(** Invariants.                                                    *)

Definition Inv (s : State) : Prop :=
  (forall i, vc_le (acks s i) (global_clock s)) /\      (* I1: ack view <= global *)
  (forall i, vc_le (acks s i) (clocks s i)) /\         (* I2: view <= local clock *)
  Forall (fun w => vc_le w (global_clock s)) (log s) /\ (* I3: log bounded *)
  Forall (fun p => vc_le p (global_clock s)) (pins s).  (* I4: pins bounded *)

Lemma max3_le : forall a b c (v : VC),
    vc_le v a -> vc_le v b -> vc_le v c -> vc_le v (vc_max a (vc_max b c)).
Proof.
  intros a b c v Ha Hb Hc k.
  change (v k <= max (a k) (max (b k) (c k))).
  apply le_trans with (m := a k).
  - exact (Ha k).
  - apply Nat.le_max_l.
Qed.

Lemma le_max3_components : forall (v a b c : VC),
    vc_le a v -> vc_le b v -> vc_le c v -> vc_le (vc_max a (vc_max b c)) v.
Proof. intros; intro i; apply Nat.max_lub; auto; apply Nat.max_lub; auto. Qed.

Lemma Inv_initial : Inv (mkState (fun _ => zero_vc) (fun _ => zero_vc) [] []).
Proof.
  unfold Inv. cbn. repeat split; intros.
  - intro z; destruct z; reflexivity.
  - intro z; destruct z; reflexivity.
  - constructor.
  - constructor.
Qed.

Lemma node_clock_le_global : forall s k,
    vc_le (clocks s k) (global_clock s).
Proof.
  intros s k. unfold global_clock. destruct k.
  - apply vc_le_max_l.
  - eapply vc_le_trans; [apply vc_le_max_l | apply vc_le_max_r].
  - eapply vc_le_trans; [apply vc_le_max_r | apply vc_le_max_r].
Qed.

Lemma write_clock_component_le : forall s i k,
    vc_le (clocks s k) (clocks (do_write s i) k).
Proof.
  intros s i k. destruct (node_eq_dec k i); subst.
  - rewrite write_clock_same. intro z.
    destruct (node_eq_dec z i); subst.
    + rewrite vc_upd_same. apply le_S. apply Nat.le_refl.
    + rewrite vc_upd_other by tauto. apply Nat.le_refl.
  - rewrite write_clock_other by tauto. apply vc_le_refl.
Qed.

Lemma write_global_monotone : forall s i,
    vc_le (global_clock s) (global_clock (do_write s i)).
Proof.
  intros s i. unfold global_clock.
  eapply le_max3_components.
  - eapply vc_le_trans; [exact (write_clock_component_le s i N0) | apply vc_le_max_l].
  - eapply vc_le_trans; [exact (write_clock_component_le s i N1) |
      eapply vc_le_trans; [apply vc_le_max_l | apply vc_le_max_r]].
  - eapply vc_le_trans; [exact (write_clock_component_le s i N2) |
      eapply vc_le_trans; [apply vc_le_max_r | apply vc_le_max_r]].
Qed.

Lemma write_preserves_inv : forall s i, Inv s -> Inv (do_write s i).
Proof.
  intros s i [I1 [I2 [I3 I4]]].
  assert (Grow : vc_le (global_clock s) (global_clock (do_write s i)))
    by exact (write_global_monotone s i).
  split.
  - (* I1: every ack view <= new global clock. *)
    intros x.
    destruct (node_eq_dec x i); subst.
    + rewrite write_acks_same. apply vc_max_le.
      * exact (vc_le_trans _ _ _ (I1 i) Grow).
      * rewrite <- write_clock_same. apply node_clock_le_global.
    + rewrite write_acks_other by tauto.
      exact (vc_le_trans _ _ _ (I1 x) Grow).
  - split.
    + (* I2 *) intros x.
      destruct (node_eq_dec x i); subst.
      * rewrite write_acks_same. apply vc_max_le.
        { exact (vc_le_trans _ _ _ (I2 i) (write_clock_component_le s i i)). }
        { exact (write_new_clock_is_local s i). }
      * rewrite write_acks_other, write_clock_other by tauto. exact (I2 x).
    + split.
      * (* I3: old entries ride the monotone global; the new entry is itself a
             component of the new global clock. *)
        apply Forall_forall. intros w Hw.
        rewrite write_log in Hw. destruct Hw as [Hnew|Hold].
        { subst w. rewrite <- write_clock_same. apply node_clock_le_global. }
        { exact (vc_le_trans _ _ _ (proj1 (Forall_forall _ _) I3 w Hold) Grow). }
      * (* I4: pins are untouched and the global clock only grows. *)
        apply Forall_forall. intros p Hp.
          exact (vc_le_trans _ _ _ (proj1 (Forall_forall _ _) I4 p Hp) Grow).
Qed.

Lemma beat_clock : forall s i j k,
    clocks (do_beat s i j) k =
    if node_eq_dec k i then vc_max (clocks s i) (clocks s j) else clocks s k.
Proof. intros; reflexivity. Qed.

Lemma beat_acks : forall s i j k,
    acks (do_beat s i j) k =
    if node_eq_dec k i
    then vc_max (acks s i) (clocks s j)
    else acks s k.
Proof. intros; reflexivity. Qed.

Lemma beat_clock_le : forall s i j k,
    vc_le (clocks s k) (clocks (do_beat s i j) k).
Proof.
  intros s i j k. destruct (node_eq_dec k i); subst.
  - rewrite beat_clock. destruct (node_eq_dec i i); [|contradiction]. apply vc_le_max_l.
  - rewrite beat_clock. destruct (node_eq_dec k i); [contradiction|]. apply vc_le_refl.
Qed.

Lemma beat_global_monotone : forall s i j,
    vc_le (global_clock s) (global_clock (do_beat s i j)).
Proof.
  intros s i j. unfold global_clock.
  eapply le_max3_components.
  - eapply vc_le_trans; [exact (beat_clock_le s i j N0) | apply vc_le_max_l].
  - eapply vc_le_trans; [exact (beat_clock_le s i j N1) |
      eapply vc_le_trans; [apply vc_le_max_l | apply vc_le_max_r]].
  - eapply vc_le_trans; [exact (beat_clock_le s i j N2) |
      eapply vc_le_trans; [apply vc_le_max_r | apply vc_le_max_r]].
Qed.

Lemma beat_preserves_inv : forall s i j, Inv s -> Inv (do_beat s i j).
Proof.
  intros s i j [I1 [I2 [I3 I4]]].
  assert (Grow : vc_le (global_clock s) (global_clock (do_beat s i j)))
    by exact (beat_global_monotone s i j).
  split.
  - (* I1 *) intros x.
    destruct (node_eq_dec x i); subst.
    + rewrite beat_acks. destruct (node_eq_dec i i); [|contradiction]. apply vc_max_le.
      * exact (vc_le_trans _ _ _ (I1 i) Grow).
      * exact (vc_le_trans _ _ _ (node_clock_le_global s j) Grow).
    + rewrite beat_acks. destruct (node_eq_dec x i); [contradiction|].
      exact (vc_le_trans _ _ _ (I1 x) Grow).
  - split.
    + (* I2 *) intros x.
      destruct (node_eq_dec x i); subst.
      * rewrite beat_acks, beat_clock.
        destruct (node_eq_dec i i); [|contradiction].
        apply vc_max_le.
        { eapply vc_le_trans; [exact (I2 i) | apply vc_le_max_l]. }
        { apply vc_le_max_r. }
      * rewrite beat_acks, beat_clock.
        destruct (node_eq_dec x i); [contradiction|]. exact (I2 x).
    + split.
      * apply Forall_forall. intros w Hw.
        exact (vc_le_trans _ _ _ (proj1 (Forall_forall _ _) I3 w Hw) Grow).
      * apply Forall_forall. intros p Hp.
        exact (vc_le_trans _ _ _ (proj1 (Forall_forall _ _) I4 p Hp) Grow).
Qed.

Lemma open_preserves_inv : forall s i, Inv s -> Inv (do_open s i).
Proof.
  intros s i [I1 [I2 [I3 I4]]]. unfold do_open. split; [|split; [|split; auto]].
  - exact I1.
  - exact I2.
  - constructor.
    + exact (node_clock_le_global s i).
    + exact I4.
Qed.

Lemma close_preserves_inv : forall s, Inv s -> Inv (do_close s).
Proof.
  intros s [I1 [I2 [I3 I4]]]. unfold do_close.
  split; [|split; [|split]].
  - exact I1.
  - exact I2.
  - exact I3.
  - inversion I4; subst.
    + constructor.
    + assumption.
Qed.

(* ================================================================= *)
(** Safety of the freshness-gated reclamation.                     *)

(** Removable versions are strictly below the effective watermark, hence
    below every active pin [p] (the meet [P] of pins satisfies [P <= p]). *)
Lemma removable_below_pins : forall s L w P,
    Inv s -> snap_floor s = Some P -> vc_le L P ->
    removable w L = true ->
    forall p, In p (pins s) -> vc_le_bool p w = false.
Proof.
  intros s L w P Hinv E Hle Hrem p Hp.
  apply vc_lt_bool_iff in Hrem. destruct Hrem as [Hwle Hwne].
  destruct (vc_min_list_spec (pins s) P) as [Hforall Hmeet]; [exact E|].
    assert (HPp : vc_le P p).
    { exact (forall_in (fun v : VC => vc_le P v) (pins s) Hforall p Hp). }
    assert (H1 : vc_le w P). { exact (vc_le_trans w L P Hwle Hle). }
    assert (H2 : vc_le L p).
    { exact (vc_le_trans L P p Hle HPp). }
    destruct (vc_le_bool p w) eqn:V; [|reflexivity].
    apply vc_le_bool_iff in V.
    assert (HPw : vc_le P w).
    { exact (vc_le_trans P p w HPp V). }
    assert (HwP : vc_eq w P).
    { apply vc_le_antisym.
      - exact H1.
      - exact HPw. }
    assert (H3 : vc_eq w L).
    { apply vc_le_antisym.
      - exact Hwle.
      - exact (vc_le_trans L P w Hle HPw). }
    exfalso. apply Hwne. exact H3.
Qed.

(** [effective s h] never rises above the snapshot floor (when a snapshot is
    active); with no active snapshot it equals the heartbeat bound [h]. *)
Lemma effective_bounded : forall s h,
    match snap_floor s with
    | None => effective s h = h
    | Some p => vc_le (effective s h) p
    end.
Proof.
  intros s h. unfold effective, snap_floor.
  destruct (vc_min_list (pins s)) as [P|] eqn:E.
  - apply vc_min_le_r.
  - reflexivity.
Qed.

(** Boolean lemma: an element readable through an active pin is never removed.
    The pin hypothesis guarantees [snap_floor] is [Some]. *)
Lemma readable_not_removable : forall s L w p,
    Inv s -> In p (pins s) ->
    (forall P, snap_floor s = Some P -> vc_le L P) ->
    vc_le_bool p w = true -> removable w L = false.
Proof.
  intros s L w p Hinv Hp Hb Hr.
  destruct (vc_min_list (pins s)) as [P|] eqn:E.
  - assert (Esf : snap_floor s = Some P).
    { unfold snap_floor. exact E. }
    assert (Hle : vc_le L P) by exact (Hb P Esf).
    destruct (removable w L) eqn:R; [|reflexivity].
    exfalso.
    assert (K : vc_le_bool p w = false).
    { exact (removable_below_pins s L w P Hinv Esf Hle R p Hp). }
    congruence.
  - exfalso. apply vc_min_list_none in E. rewrite E in Hp. inversion Hp.
Qed.

(** Commutation of nested filters, and collapse when the outer test is
    implied by the inner one.  (Not present under this name in stdlib.) *)
Lemma filter_filter_comm : forall {A : Type} (f g : A -> bool) (l : list A),
    filter f (filter g l) = filter (fun x => f x && g x) l.
Proof.
  intros A f g l. induction l as [|x l IH].
  - reflexivity.
  - unfold filter at 1 2 3. fold filter.
    destruct (g x); destruct (f x); simpl;
      try (f_equal; exact IH); try exact IH; try reflexivity.
Qed.

Lemma filter_strengthen : forall {A : Type} (f g : A -> bool) (l : list A),
    (forall x, In x l -> f x = true -> g x = true) ->
    filter (fun x => f x && g x) l = filter f l.
Proof.
  intros A f g l H. induction l as [|x l IH].
  - reflexivity.
  - assert (Hl : forall y, In y l -> f y = true -> g y = true).
    { intros y Hy. apply H. right. exact Hy. }
    simpl.
    destruct (f x) eqn:Ff.
    + assert (Gg : g x = true).
      { apply (H x (or_introl eq_refl)). exact Ff. }
      rewrite Gg. simpl. f_equal. exact (IH Hl).
    + exact (IH Hl).
Qed.

(** Safe GC removes no version that any active snapshot may read. *)
Lemma gc_safe_keeps_read_set : forall s p,
    Inv s -> In p (pins s) ->
    read_set (gc_safe s) p = read_set s p.
Proof.
  intros s p Hinv Hp. unfold read_set, gc_safe.
  destruct (fresh_bool s) eqn:F; [|reflexivity].
  simpl log.
  assert (Hnd : forall w,
      vc_le_bool p w = true ->
      removable w (effective s (hb_full s)) = false).
  { intros w Hr.
    apply (readable_not_removable s (effective s (hb_full s)) w p Hinv Hp); auto.
    intros P E. pose proof (effective_bounded s (hb_full s)) as HB.
    rewrite E in HB. exact HB. }
  (** The two nested filters commute on kept elements: anything readable
      is guaranteed non-removable by [Hnd]. *)
  match goal with
  | |- filter ?f (filter ?g _) = filter ?h _ =>
      rewrite (filter_filter_comm f g)
  end.
  apply filter_strengthen.
  intros w _ V. apply Hnd in V. rewrite V. reflexivity.
Qed.

(** When a heartbeat is late the freshness gate blocks reclamation entirely. *)
Lemma gc_safe_blocked_when_stale : forall s, fresh_bool s = false -> gc_safe s = s.
Proof. intros s H; unfold gc_safe; rewrite H; reflexivity. Qed.

(** Extensionality for the 3-node universe: componentwise equality. *)
Lemma vc_pi_eq : forall a b : VC, (forall i, a i = b i) -> a = b.
Proof.
  intros a b H. extensionality i. apply H.
Qed.

(** Extensionality for the 3-node universe: componentwise order both ways. *)
Lemma vc_antisym_eq : forall a b : VC, vc_le a b -> vc_le b a -> a = b.
Proof.
  intros a b H1 H2. apply vc_pi_eq. intro i.
  apply Nat.le_antisymm; auto.
Qed.

(** A version not fully acknowledged (an active write) can never sit below the
    full heartbeat watermark. *)
Lemma active_write_not_removable : forall s w L,
    Inv s -> vc_le L (hb_full s) -> ~ vc_le w (hb_full s) ->
    removable w L = false.
Proof.
  intros s w L Hinv Hle Hactive.
  destruct (removable w L) eqn:R; [|reflexivity].
  apply vc_lt_bool_iff in R. destruct R as [Rle _].
  exfalso. apply Hactive. exact (vc_le_trans w L (hb_full s) Rle Hle).
Qed.

(** Non-GC steps never delete log entries, hence keep every old readable
    version (writes prepend; heartbeats/open/close leave the log untouched). *)
Lemma write_log_subset : forall s i w, In w (log s) -> In w (log (do_write s i)).
Proof.
  intros s i w Hw. unfold do_write. simpl. right. exact Hw.
Qed.

Lemma no_delete_keeps_reads : forall s s' p w,
    log s' = log s -> In w (read_set s p) -> In w (read_set s' p).
Proof.
  intros s s' p w E Hw. unfold read_set in *. rewrite E. exact Hw.
Qed.

Lemma write_keeps_old_reads : forall s i p w,
    In w (read_set s p) -> In w (read_set (do_write s i) p).
Proof.
  intros s i p w Hw. unfold read_set. apply filter_In.
  apply filter_In in Hw. destruct Hw as [Hw Hp].
  split; [|exact Hp]. apply write_log_subset. exact Hw.
Qed.

(** All non-close steps keep every existing pin. *)
Lemma step_pins_persist : forall s e p,
    e <> EClose -> In p (pins s) -> In p (pins (step s e)).
Proof.
  intros s e p Hne Hp. destruct e.
  - simpl. exact Hp.
  - simpl. exact Hp.
  - simpl. right. exact Hp.
  - exfalso. apply Hne. reflexivity.
  - unfold step, gc_safe. destruct (fresh_bool s); simpl; exact Hp.
  - simpl. exact Hp.
Qed.

(** Every event preserves the inductive invariant. *)
Lemma step_preserves_inv : forall s e, Inv s -> Inv (step s e).
Proof.
  intros s e Hinv. destruct e.
  - exact (write_preserves_inv s i Hinv).
  - exact (beat_preserves_inv s i j Hinv).
  - exact (open_preserves_inv s i Hinv).
  - exact (close_preserves_inv s Hinv).
  - unfold step, gc_safe. destruct (fresh_bool s) eqn:Fr.
    + destruct Hinv as [I1 [I2 [I3 I4]]]. repeat split; auto.
      apply Forall_forall. intros w Hw. apply filter_In in Hw.
      destruct Hw as [Hw _].
      exact (proj1 (Forall_forall (fun v => vc_le v (global_clock s)) (log s)) I3 w Hw).
    + exact Hinv.
  - unfold step, gc_buggy.
    destruct Hinv as [I1 [I2 [I3 I4]]]. repeat split; auto.
    apply Forall_forall. intros w Hw. apply filter_In in Hw.
    destruct Hw as [Hw _].
    exact (proj1 (Forall_forall (fun v => vc_le v (global_clock s)) (log s)) I3 w Hw).
Qed.

(** Trace theorem: for a snapshot pin opened before the trace and never closed,
    every version readable at open time remains readable afterwards, under the
    freshness-gated policy and without relaxed GC. *)
Lemma trace_reads_not_lost : forall es s s',
    Inv s -> s' = run s es ->
    Forall (fun e => match e with EGCBuggy _ => False | _ => True end) es ->
    forall p, In p (pins s) ->
      (forall t, In t es -> t <> EClose) ->
      forall w, In w (read_set s p) -> In w (read_set s' p).
Proof.
  induction es as [|e es IH]; intros s s' Hinv Hrun Hsafe p Hp Hnoclose w Hw.
  - simpl in Hrun; subst; exact Hw.
  - simpl in Hrun. inversion Hsafe as [|? ? H1 H2].
    set (s1 := step s e).
    assert (Hinv1 : Inv s1).
    { exact (step_preserves_inv s e Hinv). }
    assert (Hkeep : In w (read_set s1 p)).
    { destruct e.
      - apply write_keeps_old_reads. exact Hw.
      - apply no_delete_keeps_reads with (s := s); auto.
      - apply no_delete_keeps_reads with (s := s); auto.
      - exfalso. exact (Hnoclose EClose (or_introl eq_refl) eq_refl).
      - (** GC changes the log but keeps the read set, which is exactly
            what we need. *)
        change (In w (read_set (gc_safe s) p)).
        rewrite (gc_safe_keeps_read_set s p Hinv Hp). exact Hw.
      - exfalso. exact H1. }
    assert (Hp1 : In p (pins s1)).
    { apply step_pins_persist; [|exact Hp].
      intros E. exact (Hnoclose EClose (or_introl E) eq_refl). }
    exact (IH s1 s' Hinv1 Hrun H2 p Hp1
             (fun t Ht => Hnoclose t (or_intror Ht)) w Hkeep).
Qed.

(* ================================================================= *)
(** Counterexample: relaxing the heartbeat-delay gate alone.       *)

Module Counterexample.

  (* N0 writes w1=(1,0,0), heartbeated to every replica. *)
  Definition c1 := mkvc 1 0 0.
  (* N0 writes again: w2=(2,0,0), its still-active, not fully acked write. *)
  Definition w2 := mkvc 2 0 0.
  (* N1 merges w2 and then writes w3=(2,1,0). *)
  Definition w3 := mkvc 2 1 0.

  (* N2 is partitioned after acking c1: its view stays at (1,0,0).
     N0 and N1 have converged at (2,1,0). *)
  Definition s_bug : State := {|
    clocks := fun i => match i with
                       | N0 => w3 | N1 => w3 | N2 => c1 end;
    acks   := fun i => match i with
                       | N0 => w3 | N1 => w3 | N2 => c1 end;
    log    := [w3; w2; c1];
    pins   := []
  |}.

  Definition responders : list Node := [N0; N1].
  Definition W_relaxed : VC := ack_meet s_bug responders.
  Definition W_full    : VC := hb_full s_bug.

  (* The late heartbeat is observable: freshness fails. *)
  Example freshness_fails : fresh_bool s_bug = false.
  Proof. reflexivity. Qed.

  (* Therefore the safe policy blocks and keeps the whole log. *)
  Example safe_policy_blocks : gc_safe s_bug = s_bug.
  Proof. reflexivity. Qed.

  (* The relaxed watermark is (2,1,0); the full watermark is only (1,0,0). *)
  Example watermarks : W_relaxed = mkvc 2 1 0 /\ W_full = mkvc 1 0 0.
  Proof.
    split; apply vc_antisym_eq;
      intro i; destruct i; reflexivity.
  Qed.

  (* w2 is an active write: not acknowledged below the full watermark. *)
  Example w2_active : vc_le_bool w2 W_full = false.
  Proof. reflexivity. Qed.

  (* Yet relaxed GC marks w2 reclaimable, and actually removes it. *)
  Example relaxed_removes_w2 :
    removable w2 W_relaxed = true /\
    In w2 (log s_bug) /\
    ~ In w2 (log (gc_buggy s_bug responders)).
  Proof.
    split; [reflexivity|]. split; [simpl; auto|].
    intro H. apply filter_In in H. destruct H as [_ H].
    simpl in H. discriminate.
  Qed.

  (* Same state, only the freshness gate differs: safe keeps, relaxed deletes.
     The relaxed watermark (2,1,0) removes both active write w2=(2,0,0) and
     the older c1=(1,0,0), leaving only w3. *)
  Example policies_diverge :
    log (gc_safe s_bug) = log s_bug /\
    log (gc_buggy s_bug responders) = [w3].
  Proof.
    split.
    - reflexivity.
    - unfold gc_buggy.
      set (L := effective s_bug (ack_meet s_bug responders)).
      assert (HE : L = w3).
      { apply vc_antisym_eq; intro i; destruct i; reflexivity. }
      rewrite HE. simpl. reflexivity.
  Qed.

End Counterexample.

(* ================================================================= *)
(** Second failure mode: omitting the snapshot pin.                *)

Module PinOmission.

  Definition p  := mkvc 1 0 0.   (** long transaction still open *)
  Definition w1 := mkvc 1 0 0.
  Definition w4 := mkvc 2 1 0.

  Definition s_pin : State := {|
    clocks := fun _ => w4;
    acks   := fun _ => w4;
    log    := [w4; w1];
    pins   := [p]
  |}.

  (* Correct policy: the pin floor (1,0,0) protects w1 (p <= w1). *)
  Example safe_keeps_history :
    In w1 (log (gc_safe s_pin)) /\
    read_set (gc_safe s_pin) p = read_set s_pin p.
  Proof.
    split; [simpl; auto|].
    unfold read_set, gc_safe. reflexivity.
  Qed.

  (* Pin omitted from the computation: watermark (2,1,0), w1 < watermark and
     is deleted even though the open snapshot still reads it. *)
  Definition buggy_watermark_no_pin : VC := w4.

  Example omission_deletes_read_version :
    removable w1 buggy_watermark_no_pin = true /\ vc_le p w1.
  Proof.
    split.
    - reflexivity.
    - intro i; destruct i; reflexivity.
  Qed.

End PinOmission.
