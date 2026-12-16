From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells Increment CountWord GCNewCode
  GCReference ReferenceTrace ReferenceTrack.

Local Open Scope string_scope.

Lemma create_trace_site rt a tr d :
  trace_site rt a tr d false (new_reference_blocks rt a tr d).
Proof. by constructor. Qed.

Section Create.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  (* The registration callback observes a count of one. The continuation
     chooses what to recover after any reentrant code. *)
  Theorem wp_new_reference_trace api rt p hook Q :
    fntbl_entry api (impl_new_reference rt) -∗ count_space p -∗ tracer_state rt hook -∗
    (low_count p 1 -∗ upper_half p -∗ tracer_state rt hook -∗ tracer_visit hook p false Q) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hapi [#Hb Hp] Htracer Hvisit".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tr [|d [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Htr & Hd & _)".
      iExists (λ _, (a ↦|void*| ∗ tr ↦|void*| ∗ d ↦|void*| ∗ Q)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Htr & Hd & HQ)". by iFrame. }
      fold (new_reference_blocks rt a tr d).
      iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_get_member _ (val_of_loc p) p struct__object "ob_refcnt" ⊤ with "Hb");
        [apply val_to_of_loc|by eexists|].
      iNext. rewrite /GetMemberLoc /= shift_loc_0.
      iApply (wps_store _ _ _ (IntOp i64) with "Hp"); first done.
      iIntros (Hp) "Hp". iDestruct (initial_count _ Hp with "Hb Hp") as "[Hlo Hhi]".
      iApply (wps_reftracer_track _ _ _ _ _ _ _ _ Q _ (create_trace_site rt a tr d)
        with "[$Ha] Htr Hd Htracer (Hvisit Hlo Hhi)"); first done.
      iIntros "Ha Htr Hd HQ". iApply wps_goto; [reflexivity|iNext]. iApply wps_return.
      iFrame "Htr Hd HQ". by iApply forget_word.
  Qed.

  Theorem wp__Py_NewReference_trace api helper rt p hook Q :
    fntbl_entry api (impl__Py_NewReference helper) -∗
    fntbl_entry helper (impl_new_reference rt) -∗ count_space p -∗ tracer_state rt hook -∗
    (low_count p 1 -∗ upper_half p -∗ tracer_state rt hook -∗ tracer_visit hook p false Q) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hhelper Hp Htracer Hvisit". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_new_reference_trace with "Hhelper Hp Htracer Hvisit") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. iFrame "HQ". by iApply (forget_pointer with "Ha").
  Qed.
End Create.
