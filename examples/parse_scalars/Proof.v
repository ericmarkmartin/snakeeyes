From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects IntegerWidths IndexedInteger
  Integral Truth Text Indexed ParseArgs ParseScalars.
From SnakeEyes.CAPI Require Import Binary Forward Stack StackPair Reference
  AsciiConversion ParseArgs ParseUnits ParseProfile ParseScalars.
From SnakeEyes.Examples.ParseScalars Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation parse := (scalar_api m runtime receiver).
  Local Notation transfer := (wp_forward_scalars m runtime receiver).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Lemma wp_scalar client api :
    fntbl_entry client (impl_client_scalar api) -∗
    parse [IntOut] api -∗
    parse [IntOut] client.
  Proof.
    apply (transfer [IntOut]
      ["out"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_pair client api :
    fntbl_entry client (impl_client_pair api) -∗
    parse [IntOut;SizeOut] api -∗
    parse [IntOut;SizeOut] client.
  Proof.
    apply (transfer [IntOut;SizeOut]
      ["flag";"count"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_small client api :
    fntbl_entry client (impl_client_small api) -∗
    parse [UCharOut;ShortOut;UShortOut] api -∗
    parse [UCharOut;ShortOut;UShortOut] client.
  Proof.
    apply (transfer [UCharOut;ShortOut;UShortOut]
      ["byte";"number";"mask"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_chars client api :
    fntbl_entry client (impl_client_chars api) -∗
    parse [CharOut;IntOut;IntOut;IntOut] api -∗
    parse [CharOut;IntOut;IntOut;IntOut] client.
  Proof.
    apply (transfer [CharOut;IntOut;IntOut;IntOut]
      ["octet";"point";"flag";"number"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_words client api :
    fntbl_entry client (impl_client_words api) -∗
    parse [UIntOut;LongOut;ULongOut;LongLongOut;ULongLongOut] api -∗
    parse [UIntOut;LongOut;ULongOut;LongLongOut;ULongLongOut] client.
  Proof.
    apply (transfer [UIntOut;LongOut;ULongOut;LongLongOut;ULongLongOut]
      ["bits";"number";"mask";"wide";"full"] client api); [done|check_forwarder].
  Qed.

  Theorem wp_read_scalar client api h f t a x fmt w :
    storage a = IntOut ->
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling a) fmt ->
    fntbl_entry client (impl_client_read_scalar api) -∗ parse [IntOut] api -∗
    input h t -∗ name f fmt -∗ runtime w None -∗
    WP call_pair client h f.1 {{ scalar_post m runtime receiver h f t a x fmt w }}.
  Proof.
    iIntros (Hty Ht Hfmt) "Hfn Hapi Ht Hfmt Hw".
    iApply (wp_pair_local (it_layout i32) "args" "fmt" "value" with "Hfn");
      [done|done|done|].
    iIntros (l k p Hl Hk) "Hl Hk Hp".
    iPoseProof (wp_scalar_call m runtime receiver api h f t a x fmt w p Hty Ht Hfmt
      with "Hapi Ht Hfmt Hp Hw") as "H".
    iApply wps_goto. { rewrite /pair_local_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iDestruct (forget_pointer _ _ Hl with "Hl") as "Hl".
    iDestruct (forget_pointer _ _ Hk with "Hk") as "Hk".
    iApply @wp_value. iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[(%Hv & Hp & H)|(%Hv & %Hp & H)]".
    - iApply wps_if; first exact Hv. simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return. by iFrame.
    - iDestruct "H" as (n z Hz) "[Hp H]".
      iApply wps_if; first exact Hv. simpl. iApply wps_goto.
      { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hp Hz with "Hp"). iIntros "Hp".
      iDestruct (forget_int _ _ _ _ Hp Hz with "Hp") as "Hp".
      iApply wps_return. by iFrame.
  Qed.

  (* The client's failure value can also be the exact parsed integer. *)
  Corollary wp_read_minus_one client api h f t x fmt w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [105] fmt -> integer_payload (base (integers m)) w x = Some (-1) ->
    fntbl_entry client (impl_client_read_scalar api) -∗ parse [IntOut] api -∗
    input h t -∗ name f fmt -∗ runtime w None -∗
    WP call_pair client h f.1 {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      input h t ∗ name f fmt ∗ runtime w None }}.
  Proof.
    iIntros (Ht Hfmt Hx) "Hfn Hapi Ht Hfmt Hw".
    iPoseProof (wp_read_scalar client api h f t IntChecked x fmt w eq_refl Ht Hfmt
      with "Hfn Hapi Ht Hfmt Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after [Hstep Hv]) "Hw".
    apply (int_exact m x w (-1) out after Hx ltac:(done)) in Hstep as [-> ->]. by iFrame.
  Qed.

  Theorem wp_after_truth client api h f t x y fmt w b mid p q prev old :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    matches_body [112;110] fmt ->
    (forall r after, truth m x w r after -> r = Returned b /\ after = mid) ->
    fntbl_entry client (impl_client_pair api) -∗ parse [IntOut;SizeOut] api -∗
    input h t -∗ name f fmt -∗ saved i32 p prev -∗ saved ssize_t q old -∗ runtime w None -∗
    WP unit_call scalar_args client (h,f,[(Predicate,p,prev);(SignedSize,q,old)]) {{ v,
      input h t ∗ name f fmt ∗ stored i32 p (truth_int IsTrue b) ∗ ∃ result after,
      ⌜indexed_size (integers m) y mid result after ∧
        val_to_Z v i32 = Some (encode_result (λ _, 1) 0 result).1⌝ ∗
      size_destination q old result ∗ runtime after (pending result) }}.
  Proof.
    iIntros (Ht Hfmt Htst) "Hfn Hapi Ht Hfmt Hp Hq Hw".
    iPoseProof (wp_pair with "Hfn Hapi") as "Hparse".
    iApply (wp_truth_size m runtime receiver client h f t x y fmt w b mid p q prev old
      Ht Hfmt Htst with "Hparse Ht Hfmt Hp Hq Hw").
  Qed.
End Clients.
