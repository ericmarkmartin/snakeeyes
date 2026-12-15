From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck ListResizeCheck ListResizeFrame
  ListResizeTarget ListResize ListSlots ListSliceFrame ListSliceGate ListSliceDelete ListMove.

Local Open Scope Z_scope.

Section Fast.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_list_resize_keep env r p base n target cap v :
    val_to_Z v i64 = Some target -> 0 < target ≤ max_int i64 ->
    target ≤ n -> 0 ≤ cap -> keeps_storage cap target = true ->
    resize_entries env r -∗ list_header p base n cap -∗
    WP call_index (resize_api r) p v
      {{ ret, ⌜ret = i2v 0 i32⌝ ∗ list_header p base target cap }}.
  Proof.
    iIntros (Hv Htarget Hn Hcap Hkeep) "Hresize Hheader".
    iPoseProof (wp_list_resize_to env r p base n target cap v False (λ fresh, ⌜fresh = base⌝)%I
      Hv Htarget ltac:(lia) ltac:(lia) Hcap with "Hresize Hheader []") as "Hcall".
    { by rewrite /target_request Hkeep. }
    iEval (rewrite /adjusted_capacity Hkeep) in "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (ret) "[(_ & _ & [])|[$ Hfresh]]".
    iDestruct "Hfresh" as (fresh) "[Hheader ->]". done.
  Qed.

  (* A positive target in the upper half of the allocated range
     uses Py_SET_SIZE alone. Neither reallocation nor diagnostics
     are needed on this path. *)
  Lemma wp_delete_keep env r e api p t flags base pre y post n cap iv jv (Φ : val -> iProp Σ) :
    feature flags (1 ≪ 25) = true -> val_to_Z iv i64 = Some (Z.of_nat (length pre)) ->
    val_to_Z jv i64 = Some (Z.of_nat (length pre) + 1) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> 1 < n ≤ max_int i64 ->
    tail_bytes post ≤ max_int i64 -> keeps_storage cap (n-1) = true -> sl_resize e = resize_api r ->
    delete_entries e api -∗ resize_entries env r -∗
    object_type p t -∗ type_flags t flags -∗ list_header p base n cap -∗
    list_slots token base (pre ++ y :: post) cap -∗
    (object_type p t -∗ type_flags t flags -∗ list_header p base (n-1) cap -∗
      list_slots token base (pre ++ post) cap -∗
      WP call_ptr (sl_xdecref e) y {{ _, Φ (i2v 0 i32) }}) -∗
    WP slice_call api p iv jv {{ Φ }}.
  Proof.
    iIntros (Hflag Hi Hj Hlen Hrange Hlimit Hkeep Hapi)
      "Hentries Hresize Hp Hflags Hheader Hslots Hrelease".
    iDestruct (list_slots_fit with "Hslots") as %Hcap.
    iApply (wp_PyList_SetSlice_one _ _ _ _ _ _ _ pre y post n _ _ _ _ Hflag Hi Hj Hlen Hlimit
      with "Hentries Hp Hflags Hheader Hslots").
    iIntros "Hp Hflags". rewrite /deletion_service decide_False; last lia.
    iIntros (v Hv) "Hheader Hslots". rewrite Hapi.
    iPoseProof (wp_list_resize_keep env r _ _ n _ cap _ Hv ltac:(lia) ltac:(lia)
      ltac:(lia) Hkeep with "Hresize Hheader") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (ret) "[-> (Hsize & Hcap & Hitems)]".
    iExists true. iSplit; first done. iExists base. iFrame "Hitems". iIntros "Hitems".
    by iApply ("Hrelease" with "Hp Hflags [$Hsize $Hcap $Hitems] Hslots").
  Qed.
End Fast.
