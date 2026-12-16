From Stdlib Require Import ZArith List Lia.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Length Truth
  Condition Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength
  AppendTruth ResolvedTruth.
From SnakeEyes.Iris Require Import Contract Ownership Publication Realization GraphList GraphMeasure
  GraphCondition GraphSize GraphTruth ResolvedDispatch SequenceBootstrap GraphListExample
  GraphSignedExample AppendLength AppendLengthExample AppendTruth.

(* Identities 8 and 14 have distinct derived classes. Their sequence
   methods append themselves. Only 8 installs the Boolean method. *)
Definition inherited := SequenceHeader 15 ∅ [].
Definition tuple := fresh_header effects TuplePayload.
Definition all_classes := <[15 := Some (ObjectRecord 0 (ClassBases [1]) ∅ [])]> classes.
Definition mixed := QueueState
  (put_payload
    (put_payload
      (put_payload
        (put_payload (SequenceWorld all_classes ∅) 8 derived (Published ListPayload [5]))
        12 header (Published ListPayload [8]))
      13 tuple (Published TuplePayload []))
    14 inherited (Published ListPayload [4])) [] [] [9].
Definition appended := edit mixed 8 derived [5;8].

Local Notation state := (queue_state nat).
Definition enabled (_ : state) x := Nat.eqb x 8.
Local Notation available := SignedScript.available.
Local Notation marked := (λ _ : nat, @None bool).
Local Notation mp m := (AppendLength.mapping config m).
Local Notation sq m n := (AppendLength.callbacks config profile m n).
Local Notation decide_bool := (AppendTruth.has_bool enabled).
Local Notation ask := (AppendLength.respond config profile true).
Local Notation test m n :=
  (Runtime.AppendTruth.test config profile m n enabled true).

Section Methods.
  Variable m : Z.
  Variable n : length_value m.
  Local Notation effective :=
    (GraphTruth.choice config m (sq m n) available marked decide_bool).
  Local Notation selected :=
    (ResolvedTruth.select config m (sq m n) available marked decide_bool).

  (* All three use the mapping suite, with three distinct targets. *)
  Lemma shared_route :
    effective mixed 12 = LengthSlot (Via MappingSize) /\
    effective mixed 13 = LengthSlot (Via MappingSize) /\
    effective mixed 14 = LengthSlot (Via MappingSize).
  Proof. repeat split; reflexivity. Qed.

  Lemma different_methods :
    selected mixed 12 = LengthSlot (inr (Payload ListPayload)) /\
    selected mixed 13 = LengthSlot (inr (Payload TuplePayload)) /\
    selected mixed 14 = LengthSlot (inr MappingMethod) /\
    selected mixed 8 = BoolSlot (inl Predicate).
  Proof. repeat split; reflexivity. Qed.

  Lemma test_subclass :
    effect_at (test m n 8) mixed (Returned true) appended.
  Proof.
    exact (by_status config profile m n enabled true mixed 8 derived [5]
      ltac:(split; [done|discriminate]) eq_refl).
  Qed.

  Hypothesis fit : (1 <= m)%Z.

  Lemma test_list :
    effect_at (test m n 12) mixed (Returned true) mixed.
  Proof.
    exact (GraphTruth.stored config m (sq m n) available (mp m) marked decide_bool ask
      mixed 12 ListPayload header [8] eq_refl fit).
  Qed.

  Lemma test_tuple :
    effect_at (test m n 13) mixed (Returned false) mixed.
  Proof.
    exact (GraphTruth.stored config m (sq m n) available (mp m) marked decide_bool ask
      mixed 13 TuplePayload tuple [] eq_refl ltac:(simpl; lia)).
  Qed.

  Lemma test_inherited :
    effect_at (test m n 14) mixed (Returned true) mixed.
  Proof.
    have Hmeasure := mapping_at config profile m n mixed 14 inherited [4]
      ltac:(split; [done|discriminate]).
    have Htest := GraphTruth.by_count config m (sq m n) available (mp m) marked
      decide_bool ask MappingSize mixed 14 _ _ eq_refl Hmeasure.
    destruct (count_fits config m [4] fit) as (one & Hcount & Hvalue).
    by rewrite Hcount /length_truth Hvalue in Htest.
  Qed.
End Methods.

Lemma mixed_ready : safe config mixed.
Proof.
  constructor.
  - apply check_live_exact. reflexivity.
  - reflexivity.
  - intros []. all: apply check_class_exact; reflexivity.
  - apply check_live_exact. reflexivity.
  - intros e. apply check_live_exact. reflexivity.
  - repeat constructor. set_solver.
  - intros x Hx. have -> : x = 9 by set_solver. reflexivity.
Qed.

Lemma mixed_closed : heap_closed (heap mixed).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Local Notation roots :=
  (({[+ 8 +]} ⊎ ({[+ 12 +]} ⊎ ({[+ 13 +]} ⊎ {[+ 14 +]}))) : gmultiset nat).

Section Executions.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ state}.
  Local Notation active := (GraphList.runtime config).
  Local Notation run_sequence γ η δ ζ := (AppendLength.callback config profile 7 seven γ η δ ζ).
  Local Notation run_mapping γ η δ ζ := (GraphMeasure.measure config γ η δ ζ 7 ListPayload).
  Local Notation run_bool γ η δ ζ := (AppendLength.answer config profile γ η δ ζ true).
  Local Notation read γ η δ ζ :=
    (ResolvedDispatch.read config 7 γ η δ ζ (sq 7 seven) available marked decide_bool
      (run_sequence γ η δ ζ) (run_mapping γ η δ ζ) (run_bool γ η δ ζ)).

  Lemma setup :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ mixed None ∗
      root γ 8 ∗ root γ 12 ∗ root γ 13 ∗ root γ 14.
  Proof.
    iMod (SequenceBootstrap.start config mixed roots mixed_ready)
      as (γ η δ ζ) "(Hw & _ & _ & Hr)".
    - repeat apply put_consistent. intros x h phase. by rewrite lookup_empty.
    - repeat apply public_put. by apply public_empty.
    - exact mixed_closed.
    - intros x Hx. have [->|[->|[->|->]]] : x = 8 \/ x = 12 \/ x = 13 \/ x = 14
        by multiset_solver.
      all: apply check_live_exact; reflexivity.
    - intros x Hx. inversion Hx.
    - intros x Hx. inversion Hx.
    - iEval (rewrite !big_sepMS_disj_union !big_sepMS_singleton) in "Hr".
      iModIntro. iExists γ,η,δ,ζ. iFrame "Hr". by iExists roots.
  Qed.

  Lemma choose γ η δ ζ how x y b after :
    effect_at (test 7 seven x) mixed (Returned b) after ->
    root γ x -∗ root γ y -∗ active γ η δ ζ mixed None ==∗
    root γ x ∗ root γ y ∗ root γ (pick how x y b) ∗ active γ η δ ζ after None.
  Proof.
    iIntros (Htrace) "Hx Hy Hw".
    iApply (GraphCondition.pair config γ η δ ζ (test 7 seven) (read γ η δ ζ)
      how x y mixed _ after
      (ResolvedDispatch.realize_read config 7 γ η δ ζ (sq 7 seven) available marked decide_bool
        (run_sequence γ η δ ζ) (run_mapping γ η δ ζ) (run_bool γ η δ ζ)
        (AppendLength.realize_callback config profile 7 seven γ η δ ζ)
        (realize_measure config γ η δ ζ 7 ListPayload)
        (realize_answer config profile γ η δ ζ true)) Htrace with "[] Hx Hy Hw").
    iApply (ResolvedDispatch.contract config 7 γ η δ ζ (sq 7 seven) available (mp 7)
      marked decide_bool ask (run_sequence γ η δ ζ) (run_mapping γ η δ ζ)
      (run_bool γ η δ ζ) with "[] [] []").
    - iApply sequence_contract.
    - iApply mapping_contract.
    - iApply AppendTruth.status_contract.
  Qed.

  Lemma same_table :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ appended None ∗
      root γ 8 ∗ root γ 12 ∗ root γ 13 ∗ root γ 14 ∗
      root γ 12 ∗ root γ 13 ∗ root γ 14 ∗ root γ 12.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hb & Hl & Ht & Hm)".
    iMod (choose γ η δ ζ false 12 13 true mixed (test_list 7 seven ltac:(done))
      with "Hl Ht Hw") as "(Hl & Ht & H1 & Hw)".
    iMod (choose γ η δ ζ true 13 14 false mixed (test_tuple 7 seven ltac:(done))
      with "Ht Hm Hw") as "(Ht & Hm & H2 & Hw)".
    iMod (choose γ η δ ζ false 14 8 true mixed (test_inherited 7 seven ltac:(done))
      with "Hm Hb Hw") as "(Hm & Hb & H3 & Hw)".
    iMod (choose γ η δ ζ true 8 12 true appended (test_subclass 7 seven)
      with "Hb Hl Hw") as "(Hb & Hl & H4 & Hw)".
    iModIntro. iExists γ,η,δ,ζ. iFrame.
  Qed.
End Executions.
