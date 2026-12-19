From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields Payload TypeCode TypeOps MemCopyModel
  PrependFrame PrependCount PrependRelease PrependInvoke PrependCopy PrependFill.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Pack.
  Context `{!refinedcG Σ}.

  Definition pp_entries e api size :=
    (fntbl_entry api (pp_body e) ∗ fntbl_entry (pp_size e) (impl_PyTuple_GET_SIZE size) ∗
       fntbl_entry size impl_Py_SIZE ∗ fntbl_entry (pp_copy e) memcpy_body)%I.

  Definition pp_large e t p x a k q xs Φ :=
    (∀ f v, ⌜pp_layout f⌝ -∗ ⌜val_to_Z v i64 = Some (Z.of_nat (length xs))⌝ -∗
      fntbl_entry (pp_copy e) memcpy_body -∗ pp_params f t p x a k -∗
      pp_result f ↦|void*| -∗ pp_stack f ↦|void*| -∗ pp_count f ↦ v -∗
      pp_tuple a q xs -∗ pp_small f ↦|mk_array_layout void* 5| -∗
      WPs Goto "#6" {{ pp_blocks e f, pp_post f Φ }})%I.

  (* Check the actual tuple length before choosing storage. The caller
     only owes an allocation proof when the local array is too small. *)
  Lemma wp_pp_choose e api size t p x a k q xs Φ :
    Z.of_nat (length xs) < max_int i64 ->
    pp_entries e api size -∗ pp_tuple a q xs -∗
    (if bool_decide (Z.of_nat (length xs) + 1 ≤ 5)
     then pp_target e t p x a k q xs Φ else pp_large e t p x a k q xs Φ) -∗
    WP pp_call api t p x a k {{ Φ }}.
  Proof.
    iIntros (Hrange) "(Hfn & #Hsize & #Hread & #Hcopy) (#Hbounds & Hlength & Hitems) Hnext".
    iApply (wp_pp_frame with "Hfn").
    iIntros (f Hl) "(Ht & Hp & Hx & Ha & Hk) (Hr & Hn & Hsmall & Hstack)".
    pose proof Hl as (_ & _ & _ & Ha & _ & _ & Hn & _).
    pp_jump. wps_bind.
    iPoseProof (read_PyTuple_GET_SIZE _ _ a (Z.of_nat (length xs))
      with "Hread Hsize") as "#Htuple".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Htuple") as "#Hcount".
    iApply ("Hcount" with "[$Ha $Hlength]"). iIntros (v Hv) "[Ha Hlength]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (_) "Hn". wps_bind.
    change (Z.of_nat (length xs) < 2^63-1) in Hrange.
    have Hsum : Z.of_nat (length xs) + 1 ∈ i64.
    { change (-2^63 ≤ Z.of_nat (length xs) + 1 ≤ 2^63-1). lia. }
    iApply (wp_pp_test _ _ _ _ Hn Hv Hsum with "Hn"). iIntros "Hn".
    destruct (bool_decide (Z.of_nat (length xs) + 1 ≤ 5)) eqn:Hsmall.
    - apply bool_decide_eq_true in Hsmall.
      have Hbytes : Z.of_nat (length xs) * 8 ∈ u64.
      { change (0 ≤ Z.of_nat (length xs) * 8 ≤ 2^64-1). lia. }
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      pp_jump. rewrite /AddrOf.
      iApply (wps_store _ _ _ PtrOp with "Hstack"); first apply val_of_loc_n_length.
      iIntros (_) "Hstack".
      iApply (wps_pp_fill e f t p x a k q xs (pp_small f) v 4 Φ Φ Hl Hv Hrange Hbytes
        ltac:(lia) with "Hcopy [$Ht $Hp $Hx $Ha $Hk] Hr Hstack Hn [$Hbounds $Hlength $Hitems]
          Hsmall Hnext []").
      iIntros (r) "Hs Hout". by iApply (pp_local with "Hs Hout").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" $! f v with "[] [] Hcopy [$Ht $Hp $Hx $Ha $Hk] Hr Hstack Hn
        [$Hbounds $Hlength $Hitems] Hsmall").
  Qed.

  Theorem wp_prepend_small e api size t p x a k q xs Φ :
    (length xs ≤ 4)%nat ->
    pp_entries e api size -∗ pp_tuple a q xs -∗ pp_target e t p x a k q xs Φ -∗
    WP pp_call api t p x a k {{ Φ }}.
  Proof.
    intros Hlen. iIntros "Hcode Htuple Hcall".
    iApply (wp_pp_choose with "Hcode Htuple").
    { change (Z.of_nat (length xs) < 2^63-1). lia. }
    by rewrite bool_decide_true; last lia.
  Qed.
End Pack.
