From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields Thread GCInterpreter ThreadGet ThreadInfoCode ThreadInfo.

Local Open Scope string_scope.

Section Current.
  Context `{!refinedcG Σ}.

  Definition interpreter_entries api tls :=
    (∃ name msg ensure fatal fast,
      fntbl_entry api (impl_PyInterpreterState_Get name msg ensure fatal fast) ∗
      checked_thread fast ensure tls)%I.

  Theorem wp_PyInterpreterState_Get api tls t i :
    interpreter_entries api tls -∗ loc_in_bounds i 0 -∗ thread_cell tls t -∗
    interpreter_field t i -∗
    WP Call (Val api) [] {{ v,
      ⌜v = val_of_loc i⌝ ∗ thread_cell tls t ∗ interpreter_field t i }}.
  Proof.
    iIntros "(%name & %msg & %ensure & %fatal & %fast & Hfn & Hcheck) #Hi Hcell Hfield".
    iAssert (loc_in_bounds t 0) as "#Ht"; first by iApply (field_bounds with "Hfield").
    iApply (wp_call (val_of_loc api) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|a [|b [|? ?]]]; try discriminate. simpl.
    iDestruct "Hlocals" as "(Ha & Hb & _)".
    iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ ⌜v = val_of_loc i⌝ ∗
      thread_cell tls t ∗ interpreter_field t i)%I).
    iSplitL; last by iIntros (v) "(Ha & Hb & Hr)"; iFrame.
    iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_checked_thread with "Hcheck Ht Hcell Ha"). iIntros (Ha) "Ha Hcell".
    wps_bind. iPoseProof (read_state_owner _ t i Ha) as "#Hread".
    iApply ("Hread" with "[$Ha $Hfield]"). iIntros "[Ha Hfield]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Hi"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    do 2 (iApply wps_goto; [by rewrite lookup_fmap /=|iNext];
      rewrite /subst_stmt /subst_l /subst /=).
    wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Current.
