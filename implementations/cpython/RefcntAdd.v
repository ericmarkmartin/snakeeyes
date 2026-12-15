From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe ReferenceCounts ReleaseCode Immortal
  IndexedFrame RepeatHelpersCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bulk_added n delta := if immortal n then n else (n + delta)%Z.

Section Add.
  Context `{!refinedcG Σ}.

  (* The immortal branch performs no write, even for low words below
     UINT32_MAX. The mortal branch updates the full signed 64-bit field
     and therefore needs exclusive ownership and a representable sum. *)
  Theorem wp__Py_RefcntAdd api check p v n delta q :
    val_to_Z v i64 = Some delta ->
    (immortal n = false -> q = 1%Qp ∧ n + delta ∈ i64) ->
    fntbl_entry api (impl__Py_RefcntAdd check) -∗ tests_immortal check p n q -∗
    full_count p n q -∗ WP call_index api p v
      {{ r, ⌜r = VOID⌝ ∗ full_count p (bulk_added n delta) q }}.
  Proof.
    iIntros (Hv Hsafe) "Hapi #Htest Hcount".
    iApply (wp_indexed_frame (impl__Py_RefcntAdd check) "op" "n" _ _ _ _ _
      eq_refl eq_refl Hv with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals; last discriminate.
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast". iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Htest" with "Hcount"). iIntros (u Hu) "Hcount".
    iApply wps_if; first exact Hu. rewrite /bulk_added.
    destruct (immortal n) eqn:Himm.
    - indexed_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      rewrite /indexed_post. by iFrame.
    - destruct (Hsafe eq_refl) as [-> Hsum].
      indexed_jump. indexed_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_read_count a p n 1 _ Ha with "Ha Hcount"). iIntros (w Hw) "Ha Hcount".
      iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_int_arithop _ _ _ _ n delta (n + delta)); [done|done|done|done|].
      iIntros (r Hr). iNext. have Hr' := val_to_of_Z _ _ _ _ Hr.
      iApply (wps_write_count a p n _ _ _ _ _ Ha Hr' with "Ha Hcount").
      iIntros "Ha Hcount". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      rewrite /indexed_post. by iFrame.
  Qed.

  Lemma wp_refcnt_add_signed api check p v n delta :
    val_to_Z v i64 = Some delta -> n ∈ u32 -> n < immortal_threshold -> n+delta ∈ i64 ->
    fntbl_entry api (impl__Py_RefcntAdd check) -∗ fntbl_entry check impl__Py_IsImmortal -∗
    full_count p n 1 -∗ WP call_index api p v
      {{ r, ⌜r = VOID⌝ ∗ full_count p (n+delta) 1 }}.
  Proof.
    iIntros (Hv Hrange Hn Hsum) "Hapi Himm Hcount".
    iPoseProof (wp_immortal_signed _ _ _ 1 Hrange Hn with "Himm") as "#Htest".
    iPoseProof (wp__Py_RefcntAdd _ _ _ _ n delta 1 Hv ltac:(done)
      with "Hapi Htest Hcount") as "Hrun".
    by iEval (rewrite /bulk_added /immortal bool_decide_false; last lia) in "Hrun".
  Qed.

  Lemma wp_refcnt_add_bit api check p v n delta q :
    val_to_Z v i64 = Some delta -> n ∈ u32 ->
    (immortal n = false -> q = 1%Qp ∧ n + delta ∈ i64) ->
    fntbl_entry api (impl__Py_RefcntAdd check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    full_count p n q -∗ WP call_index api p v
      {{ r, ⌜r = VOID⌝ ∗ full_count p (bulk_added n delta) q }}.
  Proof.
    iIntros (Hv Hrange Hsafe) "Hapi Himm Hcount".
    iPoseProof (wp_immortal_bit _ _ _ _ Hrange with "Himm") as "#Htest".
    by iApply (wp__Py_RefcntAdd _ _ _ _ _ _ _ Hv Hsafe with "Hapi Htest Hcount").
  Qed.
End Add.
