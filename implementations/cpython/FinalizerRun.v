From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Probe Immortal GCHeader ObjectDropType ReleaseCode FinalizerCount FinalizerTemporary
  FinalizerFromDealloc FinalizerMark FinalizerGate FinalizerTail FinalizerDispatch.

Local Open Scope Z_scope.

Section Run.
  Context `{!refinedcG Σ}.

  Lemma finalizer_full e p t :
    ⊢ finalizer_type_reader e p t (type_word p t).
  Proof.
    iIntros "Htype" (a Ha).
    iApply (read_receiver_type_from _ _ _ _ _ Ha).
    by iApply (wp_Py_TYPE_word with "Htype").
  Qed.

  (* Both calls use the cached dispatch symbols. The guard may be the
     original signed test on small counts, or the checked unsigned
     specialization when the callback can leave immortal counts. *)
  Theorem wp_run_finalizer_with api e env p t fn flags k P (post : Z -> iProp Σ) :
    skip_finalizer flags k = false ->
    finalizer_type_reader env p t P -∗
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    tests_immortal (ff_test e) p 0 1 -∗ full_count p 0 1 -∗
    finalizer_resources P p t (Some fn) flags k -∗
    (full_count p 1 1 -∗ finalizer_resources P p t (Some fn) flags k -∗
      WP call_ptr (fn_loc fn) p {{ _, finalizer_return p t (resume_finalizer e p post) }}) -∗
    WP call_ptr api p {{ v, ∃ status, ⌜val_to_Z v i32 = Some status⌝ ∗ post status }}.
  Proof.
    iIntros (Hfirst) "Hread Hfn Henv Htest Hzero Hview Hcallback".
    iApply (wp_PyObject_CallFinalizerFromDealloc with "Hfn Htest Hzero"). iIntros "Hone".
    iApply (wp_PyObject_CallFinalizer_with with "Hread Henv Hview"). iIntros "Hview".
    rewrite /finalizer_action Hfirst. by iApply ("Hcallback" with "Hone Hview").
  Qed.

  Theorem wp_run_finalizer api e env p t fn flags k (post : Z -> iProp Σ) :
    skip_finalizer flags k = false ->
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    tests_immortal (ff_test e) p 0 1 -∗ full_count p 0 1 -∗
    finalizer_view p t (Some fn) flags k -∗
    (full_count p 1 1 -∗ finalizer_view p t (Some fn) flags k -∗
      WP call_ptr (fn_loc fn) p {{ _, finalizer_return p t (resume_finalizer e p post) }}) -∗
    WP call_ptr api p {{ v, ∃ status, ⌜val_to_Z v i32 = Some status⌝ ∗ post status }}.
  Proof.
    iIntros (Hfirst) "Hfn Henv Htest Hzero Hview Hcallback".
    iApply (wp_run_finalizer_with _ _ _ _ _ _ _ _ _ _ Hfirst
      with "[] Hfn Henv Htest Hzero Hview Hcallback"). iApply finalizer_borrow.
  Qed.

  Lemma resume_mortal e p n (post : Z -> iProp Σ) :
    0 < n <= max_int i32 ->
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗ full_count p n 1 -∗
    (full_count p (n - 1) 1 -∗ post (if decide (n = 1) then 0 else -1)) -∗
    resume_finalizer e p post.
  Proof.
    iIntros (Hn) "Htest Hn Hnext". change (0 < n <= 2147483647) in Hn.
    have Himm : immortal n = false.
    { apply bool_decide_false. change (~ (2147483648 <= n)). lia. }
    iExists n,1%Qp. iFrame "Hn". iSplit; first by iPureIntro; change (0 < n <= 4294967295); lia.
    iSplit; first done. iSplitL "Htest".
    - iApply (wp_immortal_signed with "Htest").
      + change (0 <= n <= 4294967295). lia.
      + change (n < 2147483648). lia.
    - rewrite /after_resurrection /installed_count Himm. case_decide; case_decide; try lia; done.
  Qed.

  (* A callback returning exactly n ordinary references leaves n-1.
     A single temporary reference gives status zero. Retaining even
     one additional reference gives status -1 and keeps the object. *)
  Theorem wp_finalize_mortal_with api e env p t fn flags k n P (Q : iProp Σ) :
    skip_finalizer flags k = false -> 0 < n <= max_int i32 ->
    finalizer_type_reader env p t P -∗
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗ full_count p 0 1 -∗
    finalizer_resources P p t (Some fn) flags k -∗
    (full_count p 1 1 -∗ finalizer_resources P p t (Some fn) flags k -∗
      WP call_ptr (fn_loc fn) p {{ _, full_count p n 1 ∗
        finalizer_resources P p t (Some fn) flags k ∗ Q }}) -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some (if decide (n = 1) then 0 else -1)⌝ ∗
      full_count p (n - 1) 1 ∗ finalizer_resources P p t (Some fn) flags (marked_link k) ∗ Q }}.
  Proof.
    iIntros (Hfirst Hn) "Hread Hfn Henv #Htest Hzero Hview Hcallback".
    set status := if decide (n = 1) then 0 else -1.
    set post := λ r, (⌜r = status⌝ ∗ full_count p (n - 1) 1 ∗
      finalizer_resources P p t (Some fn) flags (marked_link k) ∗ Q)%I.
    iPoseProof (wp_run_finalizer_with _ _ _ _ _ _ _ _ _ post Hfirst
      with "Hread Hfn Henv [] Hzero Hview [Hcallback]") as "Hrun".
    { iApply (wp_immortal_signed with "Htest"); done. }
    { iIntros "Hone Hview". iApply (wp_wand with "(Hcallback Hone Hview)").
      iIntros (_) "(Hcount & (Hp & Hslot & Hflags) & HQ)".
      iExists flags,k. iFrame "Hflags". iIntros "Hflags".
      iApply (resume_mortal _ _ _ _ Hn with "Htest Hcount"). iIntros "Hcount".
      rewrite /post /finalizer_resources /=. by iFrame. }
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "[-> $]". done.
  Qed.

  Theorem wp_finalize_mortal api e env p t fn flags k n (Q : iProp Σ) :
    skip_finalizer flags k = false -> 0 < n <= max_int i32 ->
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗ full_count p 0 1 -∗
    finalizer_view p t (Some fn) flags k -∗
    (full_count p 1 1 -∗ finalizer_view p t (Some fn) flags k -∗
      WP call_ptr (fn_loc fn) p {{ _, full_count p n 1 ∗
        finalizer_view p t (Some fn) flags k ∗ Q }}) -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some (if decide (n = 1) then 0 else -1)⌝ ∗
      full_count p (n - 1) 1 ∗ finalizer_view p t (Some fn) flags (marked_link k) ∗ Q }}.
  Proof.
    iIntros (Hfirst Hn) "Hfn Henv Htest Hzero Hview Hcallback".
    iApply (wp_finalize_mortal_with _ _ _ _ _ _ _ _ _ _ _ Hfirst Hn
      with "[] Hfn Henv Htest Hzero Hview Hcallback"). iApply finalizer_borrow.
  Qed.
End Run.
