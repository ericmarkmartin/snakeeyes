From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Indexed Codecs Calls ParseArgs ParseGuards.
From SnakeEyes.CAPI Require Import Reference Ternary Forward Stack StackThree
  AsciiConversion ParseArgs ParseUnits ParseProfile ParseGuards.
From SnakeEyes.Examples.ParseGuards Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver type_ref owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Local Notation parse := (guard_api m runtime receiver type_ref live address).
  Local Notation transfer := (wp_forward_guards m runtime receiver type_ref live address).

  Lemma wp_builtin client api :
    fntbl_entry client (impl_client_builtin api) -∗
    parse [false] api -∗ parse [false] client.
  Proof.
    apply (transfer [false] ["out"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_checked client api :
    fntbl_entry client (impl_client_checked api) -∗
    parse [true] api -∗ parse [true] client.
  Proof.
    apply (transfer [true] ["target";"out"] client api); [done|check_forwarder].
  Qed.

  Lemma wp_checked_pair client api :
    fntbl_entry client (impl_client_checked_pair api) -∗
    parse [true;false] api -∗ parse [true;false] client.
  Proof.
    apply (transfer [true;false] ["target";"first";"second"] client api);
      [done|check_forwarder].
  Qed.

  Lemma wp_second_rejected client api h f cls t x y cls_obj p q old prev fmt w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    matches_body [79;33;83] fmt ->
    subtype (calls m) w (actual_type (calls m) w x) cls_obj = true ->
    buffer (codecs m) Bytes w y = None ->
    fntbl_entry client (impl_client_checked_pair api) -∗
    parse [true;false] api -∗ live_argument receiver h (Some t) -∗ name f fmt -∗
    type_ref cls cls_obj -∗ cell p old -∗ cell q prev -∗ runtime w None -∗
    WP unit_call guard_args client (h,f,[(Some cls,p,old);(None,q,prev)]) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ live_argument receiver h (Some t) ∗ name f fmt ∗
      type_ref cls cls_obj ∗ cell p (val_of_loc (address w x)) ∗ cell q prev ∗
      ∃ e after, ⌜mismatch m BuiltinBytes y w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hcls Hy) "Hfn Hapi Ht Hf Hcls Hp Hq Hw".
    iPoseProof (wp_checked_pair with "Hfn Hapi") as "H".
    iApply (wp_partial m runtime receiver type_ref live address client h f cls t x y cls_obj
      p q old prev fmt w Ht Hfmt Hcls Hy with "H Ht Hf Hcls Hp Hq Hw").
  Qed.

  Theorem wp_checked_hold client api promote h f cls t cls_obj x fmt w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [79;33] fmt ->
    fntbl_entry client (impl_client_checked_hold promote api) -∗
    parse [true] api -∗ xnewref_spec runtime owned live address promote -∗
    live_argument receiver h (Some t) -∗ name f fmt -∗ type_ref cls cls_obj -∗
    runtime w None -∗
    WP call_three client h (val_of_loc f.1) cls
      {{ held m runtime receiver type_ref owned address h f cls t cls_obj x fmt w }}.
  Proof.
    iIntros (Ht Hfmt) "Hfn Hapi Hpromote Ht Hfmt Hcls Hw".
    iApply (wp_three_local (void*) "args" "fmt" "target" "item" with "Hfn"); [done|done|done|].
    iIntros (a b c dest Ha Hb Hc) "Ha Hb Hc Hd".
    iPoseProof (wp_checked_calls m runtime receiver type_ref owned live address
      api promote h f cls t cls_obj x fmt w dest Ht Hfmt with "Hapi Hpromote Ht Hfmt Hcls Hd Hw") as "H".
    iApply wps_goto. { rewrite /three_local_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply @wp_value. iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[(%Hv & Hd & H)|(%Hv & %Hd & Hd & H)]".
    - iApply wps_if; first exact Hv. simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. by iFrame.
    - iApply wps_if; first exact Hv. simpl.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext.
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
      iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
      iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. by iFrame.
  Qed.
End Clients.
