From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary StackPair IntBranch Branch.
From SnakeEyes.CPython Require Import Fields Payload ListCells ListWrite ListAppendCode
  ListTake ListGrowth ListResizeFrame ListResize.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Grow.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  Definition grow_entries env e : iProp Σ :=
    (resize_entries env e ∗ fntbl_entry (append_grow env)
      (impl__PyList_AppendTakeRefListResize (resize_dec e) (append_size env) (resize_api e)))%I.

  Definition grow_request e q base n R K : iProp Σ :=
    resize_request e base (grown_slots (n+1))
      (WP call_ptr (resize_dec e) q {{ _, R }})%I
      (λ fresh, ((fresh offset{void*}ₗ n) ↦|void*| ∗ K fresh)%I).

  Definition grow_result p q base n R K v : iProp Σ :=
    ((⌜v = i2v (-1) i32⌝ ∗ list_header p base n n ∗ R) ∨
     (⌜v = i2v 0 i32⌝ ∗ ∃ fresh, list_header p fresh (n+1) (grown_slots (n+1)) ∗
       (fresh offset{void*}ₗ n) ↦ val_of_loc q ∗ K fresh))%I.

  Lemma wp__PyList_AppendTakeRefListResize env e p q base n R K :
    0 < n+1 ≤ max_int i64 ->
    grow_entries env e -∗ list_header p base n n -∗ grow_request e q base n R K -∗
    WP call_pair (append_grow env) p q {{ grow_result p q base n R K }}.
  Proof.
    iIntros (Hx) "[#Hentries #Hfn] (Hn & Hcap & Hitems) Hrequest".
    iPoseProof "Hentries" as "(_ & _ & #Hget & _)".
    iApply (wp_pair_local (it_layout i64) "self" "newitem" "len" with "Hfn"); try done.
    iIntros (a b l Ha Hb) "Ha Hb Hl".
    iPoseProof (read_list_size _ p n with "Hget") as "#Hsize".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hsize") as "#Hread".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply ("Hread" with "[$Ha $Hn]"). iIntros (nv Hnv) "[Ha Hn]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hl"); first exact (val_to_Z_length _ _ _ Hnv).
    iIntros (Hl) "Hl". wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    have Hinc : n + 1 ∈ i64.
    { change (0 < n + 1 ≤ 2^63-1) in Hx. change (-2^63 ≤ n + 1 ≤ 2^63-1). lia. }
    iApply (wp_append_length _ _ _ _ Hl Hnv Hinc with "Hl"). iIntros (v Hv) "Hl".
    iPoseProof (wp_list_resize_append _ _ _ _ _ _ _ _ Hv Hx
      with "Hentries [$Hn $Hcap $Hitems] Hrequest") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    iDestruct "Hresult" as "[(-> & Hheader & Hrelease)|[-> Hfresh]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iPoseProof (read_local b q Hb) as "#Hitem".
      iPoseProof (read_cast with "Hitem") as "#Harg".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Harg" with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hrelease"). iIntros (ignored) "HR".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iSplitL "Hl"; first by iApply (forget_int _ _ _ _ Hl Hnv with "Hl").
      iLeft. by iFrame.
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iDestruct "Hfresh" as (fresh) "((Hn & Hcap & Hitems) & Hslot & HK)".
      wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (read_local _ p Ha) as "#Hself".
      iApply (wps_list_item _ _ _ _ _ _ _ _ _ _ _ Hl Hnv with "Hself Ha Hl Hitems Hslot").
      iIntros "Ha Hl Hitems Hslot". iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iSplitL "Hl"; first by iApply (forget_int _ _ _ _ Hl Hnv with "Hl").
      iRight. iSplit; first done. iExists fresh. by iFrame.
  Qed.
End Grow.
