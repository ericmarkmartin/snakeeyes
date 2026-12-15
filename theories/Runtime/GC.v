From Stdlib Require Import Bool ZArith Lia.

(* A collection can execute arbitrary code. Keep the guard distinct from
   the switch controlling automatic collection and PyGC_Collect. *)
Record gc_state (W : Type) := GCState {
  enabled : bool;
  collecting : bool;
  payload : W
}.
Arguments GCState {W} _ _ _.
Arguments enabled {W} _.
Arguments collecting {W} _.
Arguments payload {W} _.

Inductive control := Enable | Disable | Query.

Definition switch {W} (op : control) (s : gc_state W) : gc_state W :=
  match op with
  | Enable => GCState true (collecting s) (payload s)
  | Disable => GCState false (collecting s) (payload s)
  | Query => s
  end.

Definition cycle (W : Type) := gc_state W -> nat -> nat -> gc_state W -> Prop.

Section Control.
  Context {W : Type}.
  Variable run_cycle : cycle W.

  (* The driver saves the incoming exception before entering the cycle.
     The cycle includes weakrefs, finalization and both callback phases.
     A callback may change the enabled setting even if the count is zero. *)
  Definition collect (s : gc_state W) (n : Z) (after : gc_state W) :=
    if enabled s && negb (collecting s) then
      exists reclaimed uncollectable on w,
        run_cycle (GCState true true (payload s)) reclaimed uncollectable (GCState on true w) /\
        n = Z.of_nat (reclaimed + uncollectable) /\ after = GCState on false w
    else n = 0%Z /\ after = s.

  Lemma collect_idle s n after :
    enabled s = false \/ collecting s = true ->
    (collect s n after <-> n = 0%Z /\ after = s).
  Proof.
    intros [H|H]; unfold collect; rewrite H; [reflexivity|rewrite andb_false_r; reflexivity].
  Qed.

  Lemma collect_post s n after :
    collect s n after -> (0 <= n)%Z /\ collecting after = collecting s.
  Proof.
    unfold collect. destruct (enabled s && negb (collecting s)) eqn:H.
    - apply andb_true_iff in H as [_ H]. apply negb_true_iff in H.
      intros (m & k & on & w & _ & -> & ->). simpl. split; [lia|symmetry; exact H].
    - intros [-> ->]. split; [lia|reflexivity].
  Qed.

  Lemma pause_restore s n after :
    collect (switch Disable s) n after ->
    n = 0%Z /\ switch (if enabled s then Enable else Query) after = s.
  Proof. destruct s as [on busy w]. intros [-> ->]. destruct on; split; reflexivity. Qed.
End Control.

Record gc_bits := GCBits { tracked : bool; finalized : bool }.
Inductive observation := IsTracked | IsFinalized.

Definition inspect (field : observation) (participates : bool) (bits : option gc_bits) :=
  match participates, bits with
  | true, Some b => match field with IsTracked => tracked b | IsFinalized => finalized b end
  | _, _ => false
  end.

Record gc_model (W O : Type) := {
  header : W -> O -> option gc_bits;
  (* May invoke tp_is_gc. Read the bits in the world it leaves. *)
  protocol : O -> gc_state W -> bool -> gc_state W -> Prop;
  relink : O -> bool -> W -> W -> Prop;
  dispose : O -> W -> W -> Prop
}.
Arguments header {W O} _ _ _.
Arguments protocol {W O} _ _ _ _ _.
Arguments relink {W O} _ _ _ _ _.
Arguments dispose {W O} _ _ _ _.

Section Objects.
  Context {W O : Type}.
  Variable model : gc_model W O.

  Definition observe field x s b after :=
    exists participates, protocol model x s participates after /\
      b = inspect field participates (header model (payload after) x).

  Lemma observe_known field x s b after participates bits :
    (forall p t, protocol model x s p t -> p = participates /\ t = s) ->
    header model (payload s) x = bits ->
    observe field x s b after -> b = inspect field participates bits /\ after = s.
  Proof.
    intros Hprotocol Hbits [p [Hp ->]]. destruct (Hprotocol p after Hp) as [-> ->].
    rewrite Hbits. auto.
  Qed.

  (* Tracking requires a complete traversal view. The binding supplies
     the right to manipulate the object's GC links separately. *)
  Definition can_link (on : bool) x (s : gc_state W) :=
    exists b, header model (payload s) x = Some b /\ (on = true -> tracked b = false).

  Definition update_links (on : bool) x (s after : gc_state W) :=
    exists b w, header model (payload s) x = Some b /\
      (if Bool.eqb on (tracked b) then w = payload s else relink model x on (payload s) w) /\
      header model w x = Some (GCBits on (finalized b)) /\
      after = GCState (enabled s) (collecting s) w.

  Lemma link_status on x s after b :
    header model (payload s) x = Some b -> update_links on x s after ->
    header model (payload after) x = Some (GCBits on (finalized b)).
  Proof.
    intros H (b' & w & H' & _ & Hw & ->). simpl. rewrite H in H'. congruence.
  Qed.

  Lemma untrack_twice x s mid after :
    update_links false x s mid -> update_links false x mid after -> after = mid.
  Proof.
    intros (b & w & _ & _ & H & ->) (b' & w' & H' & Hstep & _ & ->).
    simpl in *. rewrite H in H'. injection H' as <-. simpl in Hstep. subst. reflexivity.
  Qed.

  Definition untracked x (s : gc_state W) :=
    exists done_before, header model (payload s) x = Some (GCBits false done_before).

  Definition delete_storage x (s after : gc_state W) :=
    exists w, dispose model x (payload s) w /\ header model w x = None /\
      after = GCState (enabled s) (collecting s) w.

  Lemma cannot_retrack_deleted x s after :
    delete_storage x s after -> ~ can_link true x after.
  Proof.
    intros (w & _ & H & ->) (b & H' & _). simpl in H'. congruence.
  Qed.
End Objects.
