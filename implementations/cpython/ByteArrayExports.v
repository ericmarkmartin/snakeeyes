From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen StoreMember
  IndexedFrame ByteArrayViewCode ByteArrayView.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition exports_member (a : loc) :=
  ((!{PtrOp} (Val a)) at{struct_bytearrayobject} "ob_exports")%E.

Section Exports.
  Context `{!refinedcG Σ}.

  Definition array_exports p n :=
    (loc_in_bounds p 56 ∗ integer_field (p +ₗ 48) i64 n)%I.

  Lemma wp_array_exports a p n (Φ : val -> iProp Σ) :
    pointer_word a p -∗ array_exports p n -∗
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ pointer_word a p -∗ array_exports p n -∗ Φ v) -∗
    WP (use{IntOp i64} (exports_member a))%E {{ Φ }}.
  Proof.
    iIntros "Ha [#Hbound Hcount] Hnext". rewrite /exports_member.
    wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member _ _ p struct_bytearrayobject "ob_exports" with "Hbound");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_read_integer with "Hcount"). iIntros (v Hv) "Hcount".
    by iApply ("Hnext" with "[] Ha [$Hbound $Hcount]").
  Qed.

  (* The get and release slots change the same signed field. The
     increment has to fit, and release must have a live export. *)
  Lemma wps_array_exports a p n m op s Q Φ :
    int_arithop_result i64 n 1 op = Some m -> int_arithop_sidecond i64 n 1 m op ->
    pointer_word a p -∗ array_exports p n -∗
    (pointer_word a p -∗ array_exports p m -∗ WPs s {{ Q, Φ }}) -∗
    WPs (exports_member a <-{IntOp i64}
      BinOp op (IntOp i64) (IntOp i64) (use{IntOp i64} (exports_member a)) (i2v 1 i64); s)
      {{ Q, Φ }}.
  Proof.
    iIntros (Hresult Hside) "Ha Hcount Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_array_exports with "Ha Hcount"). iIntros (v Hv) "Ha [#Hbound Hcount]".
    iApply (wp_int_arithop _ _ _ _ n 1 m); [done|done|done|done|].
    iIntros (u Hu). iNext. iPoseProof (forget_integer with "Hcount") as "Hcount".
    iApply (wps_integer_member struct_bytearrayobject "ob_exports" _ _ _ _ _ p _ _ _ _
      ltac:(by eexists) ltac:(done) (val_to_of_Z _ _ _ _ Hu)
      with "[] Hbound Ha Hcount").
    { iApply read_cursor. }
    iIntros "Ha Hcount". by iApply ("Hnext" with "Ha [$Hbound $Hcount]").
  Qed.

  Theorem wp_bytearray_releasebuffer api p view n :
    0 < n -> fntbl_entry api impl_bytearray_releasebuffer -∗
    array_exports p n -∗ WP call_pair api p view {{ _, array_exports p (n - 1) }}.
  Proof.
    iIntros (Hpos) "Hfn Hcount".
    iApply (wp_pair_frame _ "obj" "view" with "Hfn"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iAssert (⌜n ∈ i64⌝)%I as %Hn.
    { iDestruct "Hcount" as "(_ & _ & %v & %Hv & _)". iPureIntro. by eapply val_to_Z_in_range. }
    have Hdec : n - 1 ∈ i64.
    { change (-2^63 ≤ n ≤ 2^63-1) in Hn. change (-2^63 ≤ n - 1 ≤ 2^63-1). lia. }
    indexed_jump. iApply (wps_array_exports a p n (n - 1) with "[$Ha] Hcount"); try done.
    iIntros "Ha Hcount". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Exports.
