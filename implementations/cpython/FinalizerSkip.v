From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Immortal ReleaseCode GCParticipation
  FinalizerFromDealloc FinalizerMark FinalizerGate FinalizerDispatch FinalizerRun.

Local Open Scope Z_scope.

Section Skip.
  Context `{!refinedcG Σ}.

  (* Missing tp_finalize and an already finalized GC object both
     return zero without entering a callback or rewriting the header. *)
  Theorem wp_skip_finalizer api e env p t target flags k :
    target = None ∨ skip_finalizer flags k = true ->
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗ full_count p 0 1 -∗
    finalizer_view p t target flags k -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ full_count p 0 1 ∗
      finalizer_view p t target flags k }}.
  Proof.
    iIntros (Hskip) "Hfn Henv #Htest Hzero Hview".
    set post := λ r, (⌜r = 0⌝ ∗ full_count p 0 1 ∗ finalizer_view p t target flags k)%I.
    iPoseProof (wp_PyObject_CallFinalizerFromDealloc _ _ _ post
      with "Hfn [] Hzero [Hview Henv]") as "Hrun".
    { iApply (wp_immortal_signed with "Htest"); done. }
    { iIntros "Hone". iApply (wp_PyObject_CallFinalizer with "Henv Hview"). iIntros "Hview".
      iAssert (resume_finalizer e p post) with "[Hview Hone]" as "Hresume".
      { iApply (resume_mortal _ _ 1 _ ltac:(done) with "Htest Hone"). iIntros "Hzero".
        rewrite /post. by iFrame. }
      destruct target as [fn|]; last done.
      destruct Hskip as [Hbad|Hskip]; first discriminate. by rewrite /finalizer_action Hskip. }
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "[-> $]". done.
  Qed.

  Corollary wp_skip_marked api e env p t fn flags k :
    have_gc flags = true ->
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗ full_count p 0 1 -∗
    finalizer_view p t (Some fn) flags (marked_link k) -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ full_count p 0 1 ∗
      finalizer_view p t (Some fn) flags (marked_link k) }}.
  Proof.
    intros Hgc. apply wp_skip_finalizer. right. by rewrite /skip_finalizer Hgc finalized_marked.
  Qed.
End Skip.
