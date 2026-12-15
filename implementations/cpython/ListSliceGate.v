From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListSlots ListSetWrite ListRegion ListMove
  ListSliceDelta ListSliceSave ListSliceCopy ListSliceMove MemMoveModel MemCopyModel ListResizeFrame ListSliceTail.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Gate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* No table access remains after a successful resize except reloading
     ob_item. Release has the full post-commit row available. Failure
     hands back the shifted table until the caller restores its contents. *)
  Definition shrink_branch e p base pre y post cap (Φ : val -> iProp Σ) (success : bool) :=
    (if success then
      ∃ fresh, list_items p fresh ∗
        (list_items p fresh -∗ WP call_ptr (sl_xdecref e) y {{ _, Φ (i2v 0 i32) }})
    else
      list_slots token base (pre ++ post) cap ∗
        (list_slots token base (pre ++ y :: post) cap -∗ Φ (i2v (-1) i32)))%I.

  Definition shrink_service e p base n cap pre y post Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some (n - 1)⌝ -∗ list_header p base n cap -∗
      list_slots token base (pre ++ post) cap -∗
      WP call_index (sl_resize e) p v {{ r,
        ∃ ok : bool, ⌜r = i2v (if ok then 0 else -1) i32⌝ ∗
          shrink_branch e p base pre y post cap Φ ok }})%I.

  Lemma wps_delete_gate e f l p base n cap pre y post Φ Ψ :
    slice_layout f -> 0 < n ->
    fntbl_entry (sl_size e) impl_Py_SIZE -∗
    sf_self f ↦ val_of_loc p -∗ number (sv_delta l) (-1) -∗ list_header p base n cap -∗
    list_slots token base (pre ++ post) cap -∗ shrink_service e p base n cap pre y post Φ -∗
    (∀ ok, sf_self f ↦ val_of_loc p -∗ number (sv_delta l) (-1) -∗
      shrink_branch e p base pre y post cap Φ ok -∗
      WPs Goto (if ok then "#19" else "#18") {{ locked_blocks e f l, Ψ }}) -∗
    WPs resize_gate e f l {{ locked_blocks e f l, Ψ }}.
  Proof.
    iIntros (Hlayout Hpos) "#Hsize Ha Hd (Hn & Hcap & Hitems) Hslots Hcall Hnext".
    iPoseProof (read_reduced_length _ _ l p n Hlayout Hpos with "Hsize") as "#Hnew".
    rewrite /resize_gate. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ (proj1 Hlayout) with "Ha"). iIntros "Ha".
    iApply ("Hnew" with "[$Ha $Hn $Hd]"). iIntros (v Hv) "(Ha & Hn & Hd)".
    iSpecialize ("Hcall" $! v with "[] [$Hn $Hcap $Hitems] Hslots"); first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    iDestruct "Hresult" as (ok ->) "Hbranch".
    iSpecialize ("Hnext" $! ok with "Ha Hd Hbranch").
    destruct ok.
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      by iApply (wps_if _ _ _ _ _ _ _ 0).
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      by iApply (wps_if _ _ _ _ _ _ _ 1).
  Qed.
End Gate.
