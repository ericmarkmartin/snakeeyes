From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result EffectProgram HookFetch CacheProgram EvalScene
  ExtendedScene ExtendedTrace CheckedTrace Evaluation.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList ExtendedInputs
  RegisteredReply RegisteredResult ExtendedCoverage ExtendedShared.
Require SnakeEyes.Iris.ExtendedExample.
From SnakeEyes.CAPI Require Import HandleTable PointerArray ArrayFraction
  ExtendedLayout ExtendedFraction ExtendedCheck CountedReply Evaluation.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.
Require SnakeEyes.Examples.Evaluation.Failure.

Section Prefix.
  Context `{!refinedcG Σ}.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation vector k := (ptr <$> Runtime.Evaluation.interleave (ExtendedScene.keywords k)).
  Local Notation both := [ptr value;ptr value].
  Local Notation qs q r := (Shares (q/2) r (q/2)).

  (* The first word serves twice, once as a positional argument
     and once as the first default. There is no second allocation. *)
  Definition storage a k q r :=
    (⌜positions tab a (ExtendedScene.input k) ∧ args a = defs a⌝ ∗
      pointer_array (args a) q both ∗ pointer_array (kws a) r (vector k))%I.

  Definition tail a q :=
    pointer_array (args a offset{void*}ₗ 1) (q/2) [ptr value].

  Lemma split_storage a k q r :
    storage a k q r ⊣⊢
      words tab (qs q r) a (ExtendedScene.input k) ∗ ⌜args a = defs a⌝ ∗ tail a q.
  Proof.
    rewrite /storage /tail /words. iSplit.
    - iIntros "(%Hpos & Hboth & Hk)". destruct Hpos as [Hpos Hsame].
      iEval (rewrite (share_prefix _ q [ptr value] [ptr value])) in "Hboth".
      iDestruct "Hboth" as "(Hfirst & Hboth & Hlast)". rewrite -Hsame.
      iSplitL "Hfirst Hk Hboth"; last by iFrame. iSplit; first done.
      iSplitL "Hfirst"; first done. iSplitL "Hk"; done.
    - iIntros "((%Hpos & Hfirst & Hk & Hboth) & %Hsame & Hlast)".
      rewrite (share_prefix _ q [ptr value] [ptr value]).
      iEval (rewrite -Hsame) in "Hboth". iSplit; first done.
      iSplitL "Hfirst Hboth Hlast"; last done.
      iSplitL "Hfirst"; first done. iSplitL "Hboth"; done.
  Qed.

  (* A fresh keyword pointer is supplied by the caller. This write
     changes only the third word and leaves the indicator untouched. *)
  Theorem wps_repair a q s Q Φ :
    storage a Duplicate q 1 -∗
    (storage a Aliases q 1 -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val (kws a offset{void*}ₗ 2) <-{PtrOp} Val (ptr right_key); s) {{ Q, Φ }}.
  Proof.
    iIntros "(%Hpos & Hvalues & Hkw) Hk".
    have Hkey : vector Duplicate !! 2%nat = Some (ptr left_key) by done.
    iApply (wps_pointer_array_write (kws a) (vector Duplicate) 2 (ptr left_key)
      (ptr right_key) s Q Φ Hkey with "Hkw").
    iIntros "Hkw". iApply "Hk". iSplit; first done. iSplitL "Hvalues"; done.
  Qed.
End Prefix.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable indicator : world scene nat -> nat -> loc.
  Variable client api probe report : loc.
  Local Notation ordinary := (registered γ pool η).
  Local Notation held k := (list_roots γ (shared k)).
  Local Notation initial_state k := (ordinary (initial k,initial_roots k) None).
  Local Notation fn := (impl_client_checked_extended report probe api).
  Local Notation missing := (reported (counted_error diagnose)).

  Definition services k := entries ExtendedScene.services pool γ η tab (shared k)
    Failure.permitted indicator missing fn client api probe report.

  Theorem wp_loan a k protected q r :
    covers (shared protected) (slots (ExtendedScene.input k)) ->
    services protected -∗ storage tab a k q r -∗ held protected -∗
    ordinary (initial k,initial_roots protected) None -∗
    WP call_extended client a {{ v,storage tab a k q r ∗ held protected ∗
      tested tab (outcome k) v ∗
      returned γ pool η (initial_roots protected) (outcome k) (final k) }}.
  Proof.
    iIntros (Hcover) "Hentry Hstorage Hloans Hw". iEval (rewrite split_storage) in "Hstorage".
    iDestruct "Hstorage" as "(Ha & %Hsame & Htail)".
    iPoseProof (ExtendedCheck.wp_program ExtendedScene.services pool γ η tab (shared protected)
      Failure.permitted indicator diagnose (Shares (q/2) r (q/2)) fn client api probe report
      a (ExtendedScene.input k) (initial k) (initial_roots protected) (outcome k) (final k)
      ExtendedExample.safe (checked_shape api probe report) (Failure.allowed k _) Hcover
      (CheckedTrace.schedule k) with "Hentry Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Ha $]". rewrite split_storage. by iFrame.
  Qed.

  Theorem wp_prefix a k q r :
    services k -∗ storage tab a k q r -∗ held k -∗ initial_state k -∗
    WP call_extended client a {{ v,storage tab a k q r ∗ held k ∗
      tested tab (outcome k) v ∗ returned γ pool η (initial_roots k) (outcome k) (final k) }}.
  Proof. exact (wp_loan a k k q r (protects _)). Qed.

  Lemma duplicate_covered : covers (shared Aliases) (slots (ExtendedScene.input Duplicate)).
  Proof.
    intros y Hy. apply elem_of_remove_dups.
    change (y ∈ slots (ExtendedScene.input Aliases)).
    cbn in Hy |- *. set_solver.
  Qed.

  (* The caller protected both candidate names before the call, so it
     still owns the replacement when the duplicate is rejected. Expose
     the concrete store as a subsequent statement. A new evaluation
     would additionally require clearing the pending exception. *)
  Theorem wp_rejected_then_store a :
    let rs := initial_roots Aliases in
    services Aliases -∗ storage tab a Duplicate 1 1 -∗ held Aliases -∗
    ordinary (initial Duplicate,rs) None -∗
    WP call_extended client a {{ v,
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ held Aliases ∗
      ordinary (final Duplicate,rs) (Some arity_error) ∗
      ∀ s Q Φ, (storage tab a Aliases 1 1 -∗ WPs s {{ Q, Φ }}) -∗
        WPs (Val (kws a offset{void*}ₗ 2) <-{PtrOp} Val (address tab right_key); s) {{ Q, Φ }} }}.
  Proof.
    iIntros (rs) "Hentry Ha Hloans Hw".
    iPoseProof (wp_loan a Duplicate Aliases 1 1 duplicate_covered with
      "Hentry Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Ha & $ & [$ _] & _ & $)".
    iIntros (s Q Φ) "Hk". by iApply (wps_repair with "Ha Hk").
  Qed.
End Client.
