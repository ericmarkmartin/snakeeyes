From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Collection Tracing
  SequenceStorage DictWalk DictStorage GraphExtension GraphProxy.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  GraphRoots GraphReplies CountedGraph DictWalk DictStorage DictionaryState DictionaryCount
  GraphExtension.
From SnakeEyes.Iris Require Import Reference ObjectCall ProxyStorage GraphProxy.
From SnakeEyes.Runtime Require Import CheckGraph KeywordExample ProxyExample.
From SnakeEyes.Iris Require Import DictionaryBootstrap ProxyObservation ProxyLifetime.
Require SnakeEyes.Iris.KeywordScenario.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation count γ η κ δ := (exact_state γ η κ δ config).
  Local Notation make γ η κ δ := (perform_known γ η κ δ config).
  Local Notation table γ κ xs := (dictionary_fact γ κ 14 1 header xs).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η κ δ,
      count γ η κ δ start roots None ∗ table γ κ cells ∗
      root γ 14 ∗ root γ 16 ∗ root γ 12 ∗ root γ 19.
  Proof.
    have Hseq : consistent (sequence_part start).
    { apply preserve_arrays; [done|apply KeywordScenario.consistent_arrays]. }
    have Hdict : dict_consistent start.
    { apply preserve_tables; [done|apply KeywordScenario.consistent_cells]. }
    iMod (bootstrap_counted start 14 header cells pins start_closed Hseq Hdict eq_refl inputs_ready)
      as (γ η κ) "(Hs & Hd & Hbad & Hoom & Hx & Hcustom & Hother & Htuple & _)".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "Hv".
    iModIntro. iExists γ,η,κ,δ. iSplitL "Hs Hv Hbad Hoom".
    - iApply (initial_state γ η κ δ config start roots with "Hs [Hv] Hbad Hoom").
      + done.
      + intros _. apply check_class_exact. vm_compute. reflexivity.
      + by rewrite /error_slot; iFrame.
    - by iFrame.
  Qed.

  Lemma reject_tuple :
    ⊢ |==> ∃ γ η κ δ, count γ η κ δ start roots (Some 8) ∗
      root γ 19 ∗ table γ κ cells.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & _ & _ & _ & Htuple)".
    iMod (make γ η κ δ start roots 19 (Raised 8) eq_refl with "Htuple Hw")
      as "(Htuple & _ & Hw)". iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma custom_mapping :
    ⊢ |==> ∃ γ η κ δ, count γ η κ δ (install config start 16)
      (roots ⊎ {[+ 18 +]}) None ∗ root γ 16 ∗ root γ 18 ∗
      ⌜target config (install config start 16) 18 = Some 16⌝.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & _ & _ & Hcustom & _)".
    iMod (make γ η κ δ start roots 16 (Returned 18) eq_refl with "Hcustom Hw")
      as "(Hcustom & Hproxy & Hw)". iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  (* The dictionary owner deletes a self-reference and then releases
     its external dictionary root. Both observations use the same proxy. *)
  Lemma visible_change :
    ⊢ |==> ∃ γ η κ δ first second, count γ η κ δ edited active None ∗ root γ 18 ∗
      table γ κ (remove_cell Nat.eqb 11 cells) ∗
      ⌜first = Some [(10,12);(11,14)] ∧ second = Some [(10,12)] ∧
        14 ∉ active ∧ 14 ∈ mark (heap edited) active ∧
        no_incoming (heap edited) 18⌝.
  Proof.
    iMod bootstrap as (γ η κ δ) "(Hw & Hd & Hx & _)".
    iMod (make γ η κ δ start roots 14 (Returned 18) eq_refl with "Hx Hw")
      as "(Hx & Hproxy & Hw)".
    iMod (observe γ η κ δ config allocated _ None 14 eq_refl with "Hproxy Hw")
      as (first Hfirst) "[Hproxy Hw]".
    change (first = Some [(10,12);(11,14)]) in Hfirst.
    iMod (delete γ η κ δ config Nat.eqb allocated _ None 14 header cells 11 11 14
      eq_refl eq_refl with "Hw Hd") as "(Hw & Hd & %Hnext)".
    destruct Hnext as [Hsource [Hrows Hisolate]].
    iMod (drop_source γ η κ δ config edited (roots ⊎ {[+ 18 +]}) 14 with "Hx Hw") as "Hw".
    iEval (rewrite removed_source) in "Hw".
    iMod (observe γ η κ δ config edited active None 14 Hsource with "Hproxy Hw")
      as (second Hsecond) "[Hproxy Hw]".
    change (second = Some [(10,12)]) in Hsecond.
    iDestruct (marked γ η κ δ config edited active None 14 Hsource with "Hproxy Hw")
      as %Hmarked.
    iModIntro. iExists γ,η,κ,δ,first,second. iFrame. iPureIntro.
    split; first done. split; first done. split; first apply no_source_root. split; first done. apply Hisolate.
    exact (fresh_isolated start 18 (record config 14) start_closed eq_refl).
  Qed.

  (* A second valid request has no free slot. The already returned
     proxy can be reclaimed while MemoryError remains pending. *)
  Lemma exhaust_then_collect :
    ⊢ |==> ∃ γ η κ δ, count γ η κ δ final rest (Some 15) ∗ retired γ 18 ∗
      table γ κ (remove_cell Nat.eqb 11 cells) ∗
      ⌜live (heap final) 14 ∧ rows config final 18 = None⌝.
  Proof.
    iMod visible_change as (γ η κ δ first second) "(Hw & Hproxy & Hd & %Hobs)".
    destruct Hobs as [_ [_ [_ [_ Hisolate]]]].
    iMod (make γ η κ δ edited active 18 (Raised 15) eq_refl with "Hproxy Hw")
      as "(Hproxy & _ & Hw)".
    iMod (collect γ η κ δ config edited rest (Some 15) 14 eq_refl
      ltac:(done) free_after_release Hisolate with "Hproxy Hw") as "(Hw & Hdead & Hresult)".
    iModIntro. iExists γ,η,κ,δ. iSplitL "Hw"; first done.
    iSplitL "Hdead"; first done. iSplitL "Hd"; done.
  Qed.
End Examples.
