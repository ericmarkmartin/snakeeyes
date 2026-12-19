From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveFields VectorDispatchFrame
  MakeTpCallFrame PrependCopy BoundCallCode BoundVectorLoan
  KeywordFrame KeywordProtocol KeywordUnpack KeywordInvoke.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Tuple.
  Context `{!refinedcG Σ}.

  (* Returning the existing tuple's bytes directly to a vector
     function does not grant a scratch slot before its first element. *)
  Lemma wps_kw_direct mt dict r c d t fn p a k q xs v Φ :
    kr_layout r -> has_layout_loc c void* -> has_layout_loc d void* ->
    val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    kr_params r t fn p -∗ c ↦ val_of_loc a -∗ d ↦ val_of_loc k -∗
    kr_count r ↦ v -∗ kr_temps r -∗ pp_tuple a q xs -∗
    bc_direct fn p a q xs Φ -∗
    WPs Goto "#5" {{ kw_blocks mt dict r c d, kw_post r c d Φ }}.
  Proof.
    iIntros (Hl Ha Hk Hv) "(Ht & Hf & Hp) Ha Hk Hn Htemps (#Hb & Hsize & Hitems) Hcall".
    pose proof Hl as (_ & Hf & Hp & Hn & _).
    vd_jump. rewrite /AddrOf. wps_bind. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iPoseProof (read_local _ a Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
      with "Hb Hcast") as "#Haddr".
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply (wp_integer_cast _ _ (Z.of_nat (length xs))); first done.
    { have Hrange := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ Z.of_nat (length xs) ≤ 2^63-1) in Hrange.
      change (0 ≤ Z.of_nat (length xs) ≤ 2^64-1). lia. }
    iIntros (u Hu). iApply @wp_value.
    iApply (wp_wand with "(Hcall [] [$Hb $Hsize $Hitems])"); first done.
    iIntros (out) "Hout". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    iPoseProof (kr_forget _ _ _ _ _ _ Hl Hv with "[$Ht $Hf $Hp] Hn Htemps") as "Hclear".
    by iFrame.
  Qed.

  Lemma wps_kw_tuple mt dict r c d t fn p a k v n Φ :
    kr_layout r -> has_layout_loc c void* -> has_layout_loc d void* ->
    val_to_Z v i64 = Some n -> 0 ≤ n ->
    kr_params r t fn p -∗ c ↦ val_of_loc a -∗ d ↦ val_of_loc k -∗
    kr_count r ↦ v -∗ kr_temps r -∗ loc_in_bounds a (ly_size struct_tupleobject) -∗
    kw_unpack dict (mt_check mt) t fn p (pp_source a) k v n Φ -∗
    WPs Goto "#1" {{ kw_blocks mt dict r c d, kw_post r c d Φ }}.
  Proof.
    iIntros (Hl Ha Hk Hv Hpos) "Hparams Ha Hk Hn Htemps #Hb Hpack".
    iPoseProof (read_local _ a Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
      with "Hb Hcast") as "#Haddr".
    vd_jump.
    iApply (wps_kw_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hk Hv
      with "Haddr Ha Hk Hparams Hn Htemps Hpack").
    iSplit.
    - iIntros "Ha Hk Hclear Hout". vd_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
    - iIntros (array names) "Ha Hk Hparams Hn Hargs Hnames Hr Hrun".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      vd_jump. vd_jump.
      iApply (wps_kw_invoke _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hv Hpos with
        "Hparams Hn Hargs Hnames Hr Hrun").
      iIntros (result Hptr) "Hpending Hcheck".
      iApply (wps_kw_check _ _ _ _ _ _ _ _ Hl Hptr with "Hpending Hcheck").
      iIntros (out) "Hclear Hout". by iFrame.
  Qed.
End Tuple.
