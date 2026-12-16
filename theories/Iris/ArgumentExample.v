From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing
  ParseArgs GraphArguments ArgumentChoice ArgumentExample.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphRoots Collection
  Tracing GraphBootstrap CountedGraph CursorState GraphArguments ArgumentHold.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !ghost_varG Σ (cursor_cell nat)}.

  Lemma roots_exact k allow :
    with_indicator (with_return Some reserved (outcome k allow)) (pending (outcome k allow)) =
    final_roots k allow.
  Proof. by rewrite /final_roots; destruct (outcome k allow). Qed.

  (* Start from three roots and a slot with arbitrary previous contents.
     Execute the parser, conditional load, promotion and caller drop.
     Trace the resulting graph using the exact final root multiset. *)
  Theorem execute k allow (old : option nat) :
    ⊢ |==> ∃ γ η p,
      tracing_state γ (after k allow) (final_roots k allow) ∗
      retired_facts γ (unused k allow) ∗
      root γ system ∗ root γ typ ∗
      error_slot γ η (pending (outcome k allow)) ∗
      indicator_root γ id (encode_result Some None (outcome k allow)).1 ∗
      handle p (result_word system typ allow target (snapshot k) old).
  Proof.
    iMod (bootstrap_graph (snapshot k) initial_roots (closed k) (ready k))
      as (γ) "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /initial_roots /reserved !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[Hsys Hty] Ht]".
    iMod (ghost_var_alloc (None : option nat)) as (η) "Hempty".
    iMod (new_cell (inr old)) as (p) "Hp".
    iMod (execute_hold γ η system typ allow target (format (shape allow)) p old
      (snapshot k) reserved with "Ht Hp [Hs Hsys Hty Hempty]") as "H".
    { by left. }
    { by iFrame. }
    iDestruct "H" as "(_ & Hp & Hx & Hw)".
    iEval (rewrite returned) in "Hx".
    iEval (rewrite /counted /counted_state returned roots_exact) in "Hw".
    iDestruct "Hw" as "(Hs & He & Hres)".
    iMod (trace_sweep γ (snapshot k) (final_roots k allow) with "[Hs Hfacts]") as
      "(Hs & Hd & _)"; first by iFrame.
    iModIntro. iExists γ,η,p. iDestruct "Hres" as "[Hsys Hty]". by iFrame.
  Qed.

  Theorem keep_member allow :
    ⊢ |==> ∃ γ η, tracing_state γ (after Single allow) (reserved ⊎ {[+ value +]}) ∗
      error_slot γ η None ∗ root γ system ∗ root γ typ ∗
      root γ value ∗ retired γ target ∗ ⌜live (after Single allow) value⌝.
  Proof.
    iMod (execute Single allow None) as (γ η p) "(Hs & Hd & Hsys & Hty & He & Hx & _)".
    iModIntro. iExists γ,η. iFrame. iSplit; last by iPureIntro; apply (kept Single allow).
    by iApply (retired_member _ _ _ _ (owner_retired Single allow ltac:(done)) with "Hd").
  Qed.

  Theorem keep_owner :
    ⊢ |==> ∃ γ η, tracing_state γ (after Empty true) (reserved ⊎ {[+ target +]}) ∗
      error_slot γ η None ∗ root γ system ∗ root γ typ ∗
      root γ target ∗ retired γ value ∗ ⌜live (after Empty true) target⌝.
  Proof.
    iMod (execute Empty true (Some value)) as (γ η p) "(Hs & Hd & Hsys & Hty & He & Hx & _)".
    iModIntro. iExists γ,η. iFrame. iSplit; last by iPureIntro; apply (kept Empty true).
    by iApply (retired_member _ _ _ _ (value_retired Empty true ltac:(done)) with "Hd").
  Qed.

  Theorem reject_pair allow :
    ⊢ |==> ∃ γ η, tracing_state γ (after Repeated allow) (reserved ⊎ {[+ typ +]}) ∗
      error_slot γ η (Some typ) ∗ root γ system ∗ root γ typ ∗
      retired γ target ∗ retired γ value.
  Proof.
    iMod (execute Repeated allow (Some value)) as (γ η p) "(Hs & #Hd & Hsys & Hty & He & _)".
    iModIntro. iExists γ,η. iFrame. iSplit.
    - by iApply (retired_member _ _ _ _ (owner_retired Repeated allow ltac:(done)) with "Hd").
    - by iApply (retired_member _ _ _ _ (value_retired Repeated allow ltac:(done)) with "Hd").
  Qed.
End Examples.
