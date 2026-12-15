From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed SequenceStorage
  DictWalk DictStorage GraphExtension ContainerAllocation ContainerPlan.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization.
From SnakeEyes.Iris Require Import Effects Loan ObjectCall Publication RealizeEffects
  RealizePublication GraphHandles GraphIndicator GraphRoots GraphReplies CountedGraph
  DictionaryState DictionaryCount ContainerAllocation.
From SnakeEyes.Runtime Require Import Collections DictFactory.
From SnakeEyes.Iris Require Import Argument Collections ContainerPlan.
From SnakeEyes.Runtime Require Import Collection Tracing KeywordExample DictFactoryExample.
From SnakeEyes.Iris Require Import DictionaryBootstrap DictFactory.
Require SnakeEyes.Iris.KeywordScenario.

Section Run.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation counted γ η κ δ := (count γ η κ δ 15).
  Local Notation table γ κ x rows := (dictionary_fact γ κ x 1 KeywordExample.header rows).
  Local Notation new γ η κ δ := (make_table γ η κ δ allocator).
  Local Notation duplicate γ η κ δ := (copy_table γ η κ δ allocator).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ initial initial_roots None ∗
      table γ κ 14 cells ∗ root γ 14.
  Proof.
    iMod (bootstrap_counted initial 14 KeywordExample.header cells pins KeywordExample.closed
      KeywordScenario.consistent_arrays KeywordScenario.consistent_cells eq_refl initial_ready)
      as (γ η κ) "(Hs & Hd & He & Hx & _)".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "Hv".
    iModIntro. iExists γ,η,κ,δ. rewrite /count storage /error_slot /resources. by iFrame.
  Qed.

  Lemma create_empty :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ empty allocated_roots None ∗
      table γ κ 14 cells ∗ table γ κ 18 [] ∗ root γ 14 ∗ root γ 18.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx)".
    iMod (new γ η κ δ initial initial_roots eq_refl class_ready with "Hw")
      as "(Hempty & Hr & Hw)".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hx Hd". iSplitL "Hw"; first done.
    by iSplitL "Hempty".
  Qed.

  Lemma duplicate_rows :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ copied allocated_roots None ∗
      table γ κ 14 cells ∗ table γ κ 18 (compact cells) ∗ root γ 14 ∗ root γ 18.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx)".
    iMod (duplicate γ η κ δ initial initial_roots 14 1 KeywordExample.header cells
      eq_refl class_ready with "Hx Hd Hw") as "(Hx & Hd & Hcopy & Hr & Hw)".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hx Hd". iSplitL "Hw"; first done.
    by iSplitL "Hcopy".
  Qed.

  (* Deleting the source's self edge does not retarget the shallow
     copy. Release both detached references and the direct source root.
     Only the copy now contributes a path to the source object. *)
  Lemma remove_source_edge :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ edited actual_roots None ∗
      table γ κ 14 remaining ∗ table γ κ 18 (compact cells) ∗ root γ 18 ∗
      ⌜14 ∉ actual_roots ∧ 14 ∈ mark (heap edited) actual_roots⌝.
  Proof.
    iMod duplicate_rows as (γ η κ δ) "(Hw & Hd & Hcopy & Hx & Hr)".
    iEval (rewrite /count storage) in "Hw". iDestruct "Hw" as "[Hs Hrest]".
    iMod (delete_dictionary_item Nat.eqb γ η κ copied allocated_roots 14
      KeywordExample.header cells 11 11 14 eq_refl with "Hs Hd") as "(Hs & Hd & Hk & Hv)".
    iMod (release_dictionary_root with "Hs Hv") as "Hs".
    iMod (release_dictionary_root with "Hs Hk") as "Hs".
    have Hcancel : ∀ (rs : gmultiset nat) x, (rs ⊎ {[+ x +]}) ∖ {[+ x +]} = rs.
    { intros. multiset_solver. }
    iEval (rewrite !Hcancel) in "Hs".
    iMod (release_dictionary_root with "Hs Hx") as "Hs".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hcopy Hd Hr". iSplitL.
    - rewrite /count storage. by iSplitL "Hs".
    - iPureIntro. exact (conj no_source_root copy_keeps_source).
  Qed.

  Lemma allocation_failure :
    ⊢ |==> ∃ γ η κ δ, counted γ η κ δ edited actual_roots (Some 15) ∗
      table γ κ 14 remaining ∗ table γ κ 18 (compact cells) ∗ root γ 18 ∗
      ⌜reserve allocator edited None = Raised 15 /\ finish allocator edited None = edited⌝.
  Proof.
    iMod remove_source_edge as (γ η κ δ) "(Hw & Hd & Hcopy & Hr & _)".
    iMod (no_capacity γ η κ δ allocator edited actual_roots None ltac:(done)
      with "Hw") as "[Hw Hfailure]".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.
End Run.
