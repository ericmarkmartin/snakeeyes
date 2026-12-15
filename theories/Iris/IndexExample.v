From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphProxy Lookup LookupProgram ProxyIndex.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan Ownership Reference
  GraphHandles GraphIndicator GraphReplies GraphRoots CountedGraph DictionaryState
  DictionaryCount ProxyStorage Realization RealizeEffects.
From SnakeEyes.Runtime Require Import Collection Tracing CheckGraph GraphExtension KeywordExample
  ProxyExample IndexExample.
From SnakeEyes.Iris Require Import DictStorage DictionaryBootstrap GraphProxy ProxyObservation
  ProxyLifetime IndexState ProxyIndex IndexRun.
Require SnakeEyes.Iris.KeywordScenario.

Section Run.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation count γ η κ δ := (exact_state γ η κ δ config).
  Local Notation store γ η κ δ := (index_state γ η κ δ config 20).
  Local Notation table γ κ xs := (dictionary_fact γ κ 14 1 header xs).
  Local Notation shorter := (remove_cell Nat.eqb 11 cells).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η κ δ, store γ η κ δ (start,roots) None ∗
      table γ κ cells ∗ root γ 14 ∗ root γ 11.
  Proof.
    have Hseq : consistent (sequence_part start).
    { do 2 (apply preserve_arrays; first done). apply KeywordScenario.consistent_arrays. }
    have Hdict : dict_consistent start.
    { do 2 (apply preserve_tables; first done). apply KeywordScenario.consistent_cells. }
    iMod (bootstrap_counted start 14 header cells pins start_closed Hseq Hdict eq_refl inputs_ready)
      as (γ η κ) "(Hs & Hd & Hbad & Hoom & Hmissing & Hx & Hkey & _)".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "Hv".
    iModIntro. iExists γ,η,κ,δ. iFrame "Hd Hx Hkey".
    iSplitR "Hmissing"; last by iFrame.
    iApply (initial_state γ η κ δ config start roots with "Hs [Hv] Hbad Hoom").
    - done.
    - intros _. apply check_class_exact. vm_compute. reflexivity.
    - by rewrite /error_slot; iFrame.
  Qed.

  (* Release the direct dictionary handle. Only the proxy keeps it
     reachable from outside the self-referential table. *)
  Lemma via_proxy :
    ⊢ |==> ∃ γ η κ δ, store γ η κ δ (allocated,active) None ∗
      table γ κ cells ∗ root γ 18 ∗ root γ 11 ∗
      ⌜14 ∉ active ∧ 14 ∈ mark (heap allocated) active⌝.
  Proof.
    iMod bootstrap as (γ η κ δ) "([Hw Hreserve] & Hd & Hx & Hkey)".
    iMod (perform_known γ η κ δ config start roots 14 (Returned 18) eq_refl with "Hx Hw")
      as "(Hx & Hview & Hw)".
    iMod (drop_source γ η κ δ config allocated _ 14 with "Hx Hw") as "Hw".
    iDestruct (marked γ η κ δ config allocated active None 14 eq_refl with "Hview Hw")
      as %Hmarked.
    iModIntro. iExists γ,η,κ,δ. iFrame. iPureIntro. split; [apply no_direct_root|done].
  Qed.

  (* Presence temporarily promotes and drops the backing object. A
     second subscript transfers a distinct root which the caller keeps. *)
  Lemma recover_source :
    ⊢ |==> ∃ γ η κ δ, store γ η κ δ (allocated,pinned) None ∗
      table γ κ cells ∗ root γ 18 ∗ root γ 11 ∗ root γ 14.
  Proof.
    iMod via_proxy as (γ η κ δ) "(Hw & Hd & Hview & Hkey & _)".
    iMod (presence_result γ η κ δ config 20 allocated active 18 14 11
      eq_refl eq_refl Propagate with "Hview Hkey Hw") as (r Hr) "(Hview & Hkey & Hw)".
    iMod (acquire γ η κ δ config 20 allocated active 18 14 11
      eq_refl eq_refl 14 eq_refl with "Hview Hkey Hw") as "(Hview & Hkey & Hx & Hw)".
    iModIntro. iExists γ,η,κ,δ. by iFrame.
  Qed.

  Lemma remove_entry :
    ⊢ |==> ∃ γ η κ δ, store γ η κ δ (edited,pinned) None ∗ table γ κ shorter ∗
      root γ 18 ∗ root γ 11 ∗ root γ 14 ∗ ⌜no_incoming (heap edited) 18⌝.
  Proof.
    iMod recover_source as (γ η κ δ) "([Hw Hreserve] & Hd & Hview & Hkey & Hx)".
    iMod (delete γ η κ δ config Nat.eqb allocated pinned None 14 header cells 11 11 14
      eq_refl eq_refl with "Hw Hd") as "(Hw & Hd & %Hnext)".
    destruct Hnext as [_ [_ Hisolate]].
    iModIntro. iExists γ,η,κ,δ. iFrame. iPureIntro. apply Hisolate.
    exact (fresh_isolated start 18 (record config 14) start_closed eq_refl).
  Qed.

  (* An optional miss clears its temporary exception. The subsequent
     ordinary read leaves KeyError pending while the proxy is retired.
     The promoted dictionary remains live even without the proxy edge. *)
  Lemma acquire_edit_retire :
    ⊢ |==> ∃ γ η κ δ, store γ η κ δ (IndexExample.retired,roots) (Some 20) ∗
      table γ κ shorter ∗ Ownership.retired γ 18 ∗ root γ 11 ∗ root γ 14 ∗
      ⌜live (heap IndexExample.retired) 14 ∧ rows config IndexExample.retired 18 = None⌝.
  Proof.
    iMod remove_entry as (γ η κ δ) "(Hw & Hd & Hview & Hkey & Hx & %Hisolate)".
    iMod (acquire_optional γ η κ δ config 20 edited pinned 18 14 11 eq_refl eq_refl
      with "Hview Hkey Hw") as "(Hview & Hkey & _ & Hw)".
    iMod (raise_missing γ η κ δ config 20 edited pinned 18 14 11 eq_refl eq_refl
      eq_refl with "Hview Hkey Hw") as "(Hview & Hkey & [Hw Hreserve])".
    iEval (rewrite replacement) in "Hw".
    iMod (collect γ η κ δ config edited roots (Some 20) 14 eq_refl
      ltac:(done) release_ready Hisolate with "Hview Hw") as "(Hw & Hdead & Hlive)".
    iModIntro. iExists γ,η,κ,δ. iSplitL "Hw Hreserve"; first by iSplitL "Hw".
    iFrame "Hd Hkey Hx". by iSplitL "Hdead".
  Qed.
End Run.
