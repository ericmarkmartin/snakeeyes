From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules ImportCache CacheStatus
  OptionalCheck CacheReplay.
From SnakeEyes.CAPI Require Import Unary Reference Exception Status ImportCache OptionalObject.
From SnakeEyes.Examples.ImportCache Require Import Code Proof.

Section Classify.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable client get drop probe : loc.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Local Notation read := (ImportCache.find m).

  Definition status_services :=
    (fntbl_entry client (impl_client_module_status probe get drop) ∗
     get_api m runtime receiver owned get ∗ decref_spec runtime owned release drop ∗
     occurred_spec runtime exception_type probe ∗ test_objects owned ∗
     test_indicator runtime exception_type)%I.

  (* No determinacy assumptions. The result distinguishes both cache
     observations, replacement cleanup and traceback trimming. *)
  Theorem wp_trace p name w :
    status_services -∗ receiver p name -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p name ∗ ∃ out after,
      ⌜status_trace m name w out after⌝ ∗ int_result runtime bool_code out after v }}.
  Proof.
    iIntros "(Hfn & Hget & Hdrop & Hprobe & Htest & Hind) Hp Hw".
    iPoseProof (wp_module_status m runtime receiver owned exception_type client get drop probe
      p name w with "Hfn Hget Hdrop Hprobe Htest Hind Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "Hw". iExists out,after.
    iFrame "Hw". iPureIntro. by apply status_exact.
  Qed.

  Section Known.
    Variable p : loc.
    Variable name old : O.
    Variable w first : W.
    Hypothesis Hobj : old ≠ none_value ops.
    Hypothesis Hfirst : effect_at (read name) w (Returned (Some old)) first.

    Theorem wp_failed_init e fault :
      effect_at (ensure_initialized m name old) first (Raised e) fault ->
      status_services -∗ receiver p name -∗ runtime w None -∗
      WP call_ptr client p {{ v, receiver p name ∗ ⌜val_to_Z v i32 = Some (-1)⌝ ∗
        ∃ released after, ⌜release old (Some e) fault released ∧ trim m e released after⌝ ∗
          runtime after (Some e) }}.
    Proof.
      iIntros (Hfail) "Hsvc Hp Hw".
      iPoseProof (wp_trace p name w with "Hsvc Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hrun) "Hw".
      apply status_exact in Hrun.
      apply (failed_init m name old w first Hobj Hfirst e fault out after Hfail)
        in Hrun as [-> (released & Hdrop & Htrim)].
      iDestruct "Hw" as "[$ Hw]". iExists released,after. by iFrame.
    Qed.

    (* The second lookup decides the status. Releases may mutate
       the cache again and need not have deterministic outcomes. *)
    Theorem wp_recheck ready seen again :
      effect_at (ensure_initialized m name old) first (Returned tt) ready ->
      effect_at (read name) ready again seen ->
      status_services -∗ receiver p name -∗ runtime w None -∗
      WP call_ptr client p {{ v, receiver p name ∗ ∃ after,
        ⌜release_path m old seen again after⌝ ∗
        int_result runtime bool_code (observed_status m old again) after v }}.
    Proof.
      iIntros (Hinit Hread) "Hsvc Hp Hw".
      iPoseProof (wp_trace p name w with "Hsvc Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hrun) "Hw".
      apply status_exact in Hrun.
      apply (replay_exact m name old w first Hobj Hfirst ready seen again Hinit Hread)
        in Hrun as [-> Hpath].
      iExists after. by iFrame.
    Qed.

    Corollary wp_replaced ready seen fresh :
      fresh ≠ old ->
      effect_at (ensure_initialized m name old) first (Returned tt) ready ->
      effect_at (read name) ready (Returned (Some fresh)) seen ->
      status_services -∗ receiver p name -∗ runtime w None -∗
      WP call_ptr client p {{ v, receiver p name ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
        ∃ mid after, ⌜release fresh None seen mid ∧ release old None mid after⌝ ∗
          runtime after None }}.
    Proof.
      iIntros (Hne Hinit Hread) "Hsvc Hp Hw".
      iPoseProof (wp_recheck ready seen _ Hinit Hread with "Hsvc Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (after Hpath) "Hw".
      iEval (rewrite /observed_status) in "Hw".
      destruct (same m fresh old); first congruence.
      destruct Hpath as (mid & Hfresh & Hold). iDestruct "Hw" as "[$ Hw]".
      iExists mid,after. by iFrame.
    Qed.
  End Known.
End Classify.
