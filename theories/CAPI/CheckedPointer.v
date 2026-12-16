From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Binding.

Section Pointer.
  Context `{!refinedcG Σ}.

  Definition on_pointer (absent : iProp Σ) (present : loc -> iProp Σ) v : iProp Σ :=
    ((⌜pointer_value v None⌝ ∗ absent) ∨
      ∃ h, ⌜pointer_value v (Some h)⌝ ∗ wp_if_precond h ∗ present h)%I.

  (* A C call stores its result in a local and branches on that local.
     Either continuation may use other resources carried through the
     store. In particular it can branch again on a second pointer. *)
  Lemma wps_pointer_branch Q Ψ c z absent present yes no join :
    c ↦|void*| -∗ on_pointer absent present z -∗
    ((c ↦|void*| -∗ absent -∗ WPs no {{ Q, Ψ }}) ∧
     (∀ h, ⌜has_layout_loc c void*⌝ -∗ c ↦ val_of_loc h -∗
       present h -∗ WPs yes {{ Q, Ψ }})) -∗
    WPs (Val c <-{PtrOp} Val z;
      if{PtrOp,join}: use{PtrOp} (Val c) then yes else no) {{ Q, Ψ }}.
  Proof.
    iIntros "Hc H Hk".
    iAssert (∃ h, ⌜val_to_loc z = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ absent) ∨ (⌜h.2 ≠ 0⌝ ∗ present h)))%I with "[H]" as "H".
    { iDestruct "H" as "[[%Hz H]|H]".
      - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
        iLeft. by iFrame.
      - iDestruct "H" as (h [Hz Hnz]) "[Htest H]". iExists h.
        iSplit; first done. iFrame "Htest". iRight. by iFrame. }
    iDestruct "H" as (h Hz) "[Htest H]".
    have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
    wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
    iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[-> Hnull]|[%Hnz Hcall]]".
    - rewrite bool_decide_false; last by intros H; apply H.
      iDestruct "Hk" as "[Hk _]". iApply ("Hk" with "[Hc] Hnull"). by iExists z; iFrame.
    - rewrite bool_decide_true; last by intros ->.
      destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
      iDestruct "Hk" as "[_ Hk]". by iApply ("Hk" with "[//] Hc Hcall").
  Qed.
End Pointer.
