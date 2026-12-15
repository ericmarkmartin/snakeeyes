From Stdlib Require Import ZArith Lia.
Local Open Scope Z_scope.

(* D identifies a process-lifetime definition. Its index is global,
   while the module stored at that index is interpreter-local. Zero
   denotes an uninitialized definition. Even a non-null slot table
   containing only the sentinel counts as a multi-phase definition. *)
Record numbering (W D : Type) := {
  ready : W -> Prop;
  last_index : W -> Z;
  index : W -> D -> Z;
  has_slots : D -> bool;
  activate : D -> W -> W -> Prop
}.
Arguments ready {W D} _.
Arguments last_index {W D} _.
Arguments index {W D} _.
Arguments has_slots {W D} _.
Arguments activate {W D} _.

Section Registration.
  Context {W D : Type}.
  Variable m : numbering W D.
  Variable limit : Z.

  Definition valid w :=
    ready m w /\ 0 <= last_index m w <= limit /\
    forall d, 0 <= index m w d <= last_index m w.

  Definition can_init d w :=
    valid w /\ (index m w d = 0 -> last_index m w < limit).

  Definition initialize d w after :=
    can_init d w /\
    if index m w d =? 0 then
      activate m d w after /\ valid after /\
      last_index m after = last_index m w + 1 /\
      index m after d = last_index m after /\
      (forall other, other <> d -> index m after other = index m w other)
    else after = w.

  Definition assigned d w :=
    if index m w d =? 0 then last_index m w + 1 else index m w d.

  Lemma initialized d w after :
    initialize d w after ->
    valid after /\ 0 < index m after d /\ index m after d = assigned d w.
  Proof.
    intros [[Hvalid Hlimit] H]. unfold assigned.
    destruct (Z.eqb_spec (index m w d) 0) as [Hz|Hnz].
    - destruct H as [_ [Hafter [Hnext [Heq _]]]]. split; [assumption|].
      destruct Hvalid as [_ [Hcounter Hbounds]]. lia.
    - subst after. split; [assumption|].
      destruct Hvalid as [_ [_ Hbounds]]. specialize (Hbounds d). lia.
  Qed.

  Lemma fresh d w after :
    initialize d w after -> index m w d = 0 ->
    forall other, index m w other < index m after d.
  Proof.
    intros H Hz other. destruct (initialized _ _ _ H) as [_ [_ Heq]].
    unfold assigned in Heq. rewrite Hz, Z.eqb_refl in Heq.
    destruct H as [[[_ [_ Hbound]] _] _]. specialize (Hbound other). lia.
  Qed.

  Lemma reusable d w after :
    initialize d w after -> can_init d after.
  Proof.
    intros H. destruct (initialized _ _ _ H) as [Hok [Hpos _]].
    split; [assumption|lia].
  Qed.

  Lemma idempotent d w mid after :
    initialize d w mid -> (initialize d mid after <-> after = mid).
  Proof.
    intros H. pose proof (reusable _ _ _ H) as Hnext.
    destruct (initialized _ _ _ H) as [_ [Hpos _]]. unfold initialize.
    destruct (Z.eqb_spec (index m mid d) 0); [lia|tauto].
  Qed.

  Lemma distinct a b w mid after :
    a <> b -> index m w b = 0 ->
    initialize a w mid -> initialize b mid after ->
    index m after a < index m after b.
  Proof.
    intros Hneq Hz Hfirst Hlast.
    assert (Hpreserve : index m mid b = 0).
    { destruct Hfirst as [_ H]. destruct (index m w a =? 0).
      - destruct H as [_ [_ [_ [_ Hkeep]]]]. rewrite Hkeep; congruence.
      - subst mid. assumption. }
    pose proof (fresh _ _ _ Hlast Hpreserve a) as Hfresh.
    destruct Hlast as [_ H]. rewrite Hpreserve, Z.eqb_refl in H.
    destruct H as [_ [_ [_ [_ Hkeep]]]]. rewrite Hkeep; assumption.
  Qed.
End Registration.
