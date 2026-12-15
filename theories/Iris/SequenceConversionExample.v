From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections SequenceStorage
  DictStorage ContainerAllocation ContainerPlan DictFactory ProjectedList DictProjection
  SequenceSnapshot SequenceConversion.
From SnakeEyes.Iris Require Import Contract Argument CollectionCall Collections Ownership
  SequenceStorage DictStorage Realization RealizeEffects RealizeOwned GraphHandles
  DictionaryState DictionaryCount DictionaryDispatch ContainerPlan ObjectCall.
From SnakeEyes.Runtime Require Import CheckGraph GraphExtension KeywordExample DictFactoryExample
  SequenceConversionExample.
From SnakeEyes.Iris Require Import SequenceConversion DictionaryBootstrap DictFactoryExample
  CurrentProjection.
Require SnakeEyes.Iris.KeywordScenario.

Section Conversions.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation world γ η κ δ := (runtime γ η κ δ 15).
  Local Notation perform γ η κ δ slot :=
    (perform_returned γ η κ δ (at_slot slot) emit methods).

  Lemma copies :
    ⊢ |==> ∃ γ η κ δ, root γ 14 ∗ root γ 19 ∗ root γ 22 ∗ root γ 22 ∗
      root γ 23 ∗ world γ η κ δ relisted None.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx)".
    iMod (perform γ η κ δ 19 ToList 14 initial 19 listed I dictionary_list
      with "Hx [Hw]") as "(Hl & Hx & Hw)"; first by iExists initial_roots.
    iMod (perform γ η κ δ 22 ToTuple 19 listed 22 converted I list_tuple
      with "Hl Hw") as "(Ht & Hl & Hw)".
    iMod (perform γ η κ δ 22 ToTuple 22 converted 22 converted I reference_again
      with "Ht Hw") as "(Hcopy & Ht & Hw)".
    iMod (perform γ η κ δ 23 ToList 22 converted 23 relisted I tuple_list
      with "Hcopy Hw") as "(Hnew & Hcopy & Hw)".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma singleton_refs :
    ⊢ |==> ∃ γ η κ δ, root γ 14 ∗ root γ 18 ∗ root γ 19 ∗
      root γ 24 ∗ root γ 24 ∗ world γ η κ δ canonical None.
  Proof.
    iMod create_empty as (γ η κ δ) "(Hw & _ & _ & Hx & Hd)".
    iMod (perform γ η κ δ 19 ToList 18 DictFactoryExample.empty 19 empty_list
      I empty_from_table with "Hd [Hw]") as "(Hl & Hd & Hw)"; first by iExists allocated_roots.
    iMod (perform γ η κ δ 22 ListAsTuple 19 empty_list 24 canonical
      (ex_intro _ [] eq_refl) initialize_empty with "Hl Hw") as "(Ht & Hl & Hw)".
    iMod (perform γ η κ δ 22 ToTuple 19 canonical 24 canonical I reuse_empty
      with "Hl Hw") as "(Hcopy & Hl & Hw)".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma subclass_state :
    ⊢ |==> ∃ γ η κ δ, root γ 19 ∗ world γ η κ δ special None.
  Proof.
    have Hfree : external_record initial 25 by split.
    have Hseq := preserve_arrays initial 25 (cls [6]) Hfree KeywordScenario.consistent_arrays.
    have Hdict := preserve_tables initial 25 (cls [6]) Hfree KeywordScenario.consistent_cells.
    have Hready : ready subclass (Allocate 19 25 (Elements ListPayload [12;14])).
    { apply available_exact. vm_compute. reflexivity. }
    have [Hs Hd] := consistency _ _ Hseq Hdict Hready.
    have Hclosed : heap_closed (heap special).
    { apply check_closed_exact. vm_compute. reflexivity. }
    have Hlive : items_live (sequence_part special) [15;19].
    { rewrite /items_live -Forall_forall -check_roots_exact. vm_compute. reflexivity. }
    iMod (bootstrap_runtime special 14 15 KeywordExample.header cells [19]
      Hclosed Hs Hd eq_refl Hlive) as (γ η κ δ) "[Hw [Hx _]]".
    iDestruct (extract with "Hw") as "[Hw _]".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma subclass_call c last :
    allowed (protocol 22) (operation c) special 19 ->
    effect_at (call 22 c 19) special (Returned 22) last ->
    ⊢ |==> ∃ γ η κ δ, root γ 19 ∗ root γ 22 ∗ world γ η κ δ last None.
  Proof.
    iIntros (Hvalid Hstep). iMod subclass_state as (γ η κ δ) "[Hx Hw]".
    iMod (perform γ η κ δ 22 c 19 special 22 last Hvalid Hstep with "Hx Hw")
      as "(Hy & Hx & Hw)".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma storage :
    ⊢ |==> ∃ γ η κ δ, root γ 19 ∗ root γ 22 ∗ world γ η κ δ direct None.
  Proof. exact (subclass_call ListAsTuple direct (ex_intro _ [12;14] eq_refl) direct_payload). Qed.

  Lemma as_tuple :
    ⊢ |==> ∃ γ η κ δ, root γ 19 ∗ root γ 22 ∗ world γ η κ δ custom None.
  Proof. exact (subclass_call ToTuple custom I subclass_tuple). Qed.

  Lemma as_list :
    ⊢ |==> ∃ γ η κ δ, root γ 19 ∗ root γ 22 ∗ world γ η κ δ override_list None.
  Proof. exact (subclass_call ToList override_list I subclass_list). Qed.
End Conversions.
