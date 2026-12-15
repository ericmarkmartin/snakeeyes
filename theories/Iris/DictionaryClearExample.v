From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Collections SequenceStorage DictWalk DictStorage
  DictFactory ProjectedList DictProjection.
From SnakeEyes.Iris Require Import Contract CollectionCall Collections Ownership SequenceStorage
  DictStorage GraphHandles GraphRoots CountedGraph DictionaryState DictionaryCount
  ContainerPlan DictionaryClear DictProjection.
From SnakeEyes.Runtime Require Import Effects EffectTrace DictionaryClear DictionaryRefill
  KeywordExample DictFactoryExample DictProjectionExample DictionaryClearExample.
From SnakeEyes.Iris Require Import ObjectCall DictFactoryExample CurrentProjection
  DictionaryRefill ClearCall.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation world γ η κ δ := (dictionary_runtime γ η κ δ 14 15).
  Local Notation self γ := (receiver γ 14).
  Local Notation ref γ := (result_reference (@eq (option nat)) (graph_handle γ)).
  Local Notation projection p :=
    (collect_call (DictProjection.model p (list_method p override)) (Project Mapping Keys)).
  Local Notation mutable := (λ w x, is_Some (stored_entries w x)).

  Lemma execute p out last :
    memory_error (factory p) = 15 ->
    effect_at (projection p 14) restored out last ->
    ⊢ |==> ∃ γ η κ δ v, ref γ out v ∗ root γ 14 ∗ world γ η κ δ last (pending out).
  Proof.
    iIntros (Hfailed Hcall).
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx)".
    iAssert (world γ η κ δ initial None) with "[Hw Hd]" as "Hw".
    { iApply (recover γ η κ δ 14 15 with "[Hw] [Hd]").
      - by iExists initial_roots.
      - by iExists KeywordExample.header,cells. }
    iPoseProof (clearing_ok γ η κ δ 14 15 reacts) as "#Hclear".
    iPoseProof (current_mapping γ η κ δ 14 p override Keys) as "#Hkeys".
    iEval (rewrite Hfailed) in "Hkeys".
    iPoseProof (run_after_clear (world γ η κ δ) (self γ) (λ _ _, True)
      (projection p) mutable (trace retiring) (clearing γ η κ 14 reacts)
      (effective γ η κ δ p override Keys) 14 14 initial
      (ex_intro _ [(10,12);(11,14)] eq_refl) (λ _ _, I)
      with "Hclear Hkeys [Hx] Hw") as "H"; first by iFrame.
    iMod (realize_clearing γ η κ 14 reacts 14 _ with "H") as (_) "H".
    iMod (realize_mapping_result γ η κ δ p override Keys 14 _ with "H")
      as (r v) "[Hr H]".
    iDestruct "H" as (after Hstep) "[[_ [_ Hx]] Hw]".
    apply (cleared_at (projection p) (trace retiring) 14 initial restored _ _
      on_return Hcall) in Hstep as [-> ->].
    iModIntro. iExists γ,η,κ,δ,v. by iFrame.
  Qed.

  Lemma success :
    ⊢ |==> ∃ γ η κ δ, root γ 19 ∗ root γ 14 ∗ world γ η κ δ projected None.
  Proof.
    iMod (execute space (Returned 19) projected eq_refl keys_at)
      as (γ η κ δ v) "(Hr & Hx & Hw)".
    iDestruct "Hr" as (ptr _) "[_ Hr]". iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma failure :
    ⊢ |==> ∃ γ η κ δ, root γ 14 ∗ world γ η κ δ restored (Some 15).
  Proof.
    iMod (execute occupied (Raised 15) restored eq_refl blocked_at)
      as (γ η κ δ v) "(_ & Hx & Hw)".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.
End Example.
