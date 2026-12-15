From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed Construction SequenceStorage BuilderProfile
  TupleView GraphTuple.

Section Arrays.
  Context `{Countable Id}.
  Variable policy : builder_profile Id.
  Local Notation view := (arrays (builder_model policy)).
  Implicit Types (w : sequence_world Id) (x : Id) (xs : list Id).

  Definition storage_probe family w (arg : Id * Z) :=
    (λ xs, at_index xs arg.2) <$> storage_contents family w arg.1.

  Lemma storage_probe_at family w x xs n :
    contents view family w x = Some xs ->
    storage_probe family w (x,n) = Some (at_index xs n).
  Proof. intros Hxs. simpl in Hxs. by rewrite /storage_probe /= Hxs. Qed.

  Lemma storage_hit_live family w x xs n y :
    consistent w -> heap_closed (sequence_heap w) ->
    contents view family w x = Some xs -> at_index xs n = Some y ->
    live (sequence_heap w) y.
  Proof.
    intros Hconsistent Hclosed. simpl. rewrite /storage_contents.
    destruct (payloads w !! x) as [[header phase]|] eqn:Hx; last discriminate.
    have Hlive := stored_slots_live w x header phase Hclosed (Hconsistent _ _ _ Hx).
    destruct family, (phase_kind phase); try discriminate; intros Hxs Hy;
      apply initialized_exact in Hxs; rewrite Hxs in Hlive;
      apply full_slots_live in Hlive; apply Hlive; by eapply index_member.
  Qed.

  Lemma storage_read_exact w xs n out after :
    array_read view xs w n out after <->
    out = tuple_answer (array_fault policy OutOfBounds) (at_index xs n) ∧ after = w.
  Proof.
    split.
    - intros Hread. destruct Hread as [y Hy|e after Hy (-> & ->)]; by rewrite Hy.
    - intros [-> ->]. destruct (at_index xs n) as [y|] eqn:Hy.
      + by apply ReadHit.
      + by apply ReadMiss.
  Qed.
End Arrays.
