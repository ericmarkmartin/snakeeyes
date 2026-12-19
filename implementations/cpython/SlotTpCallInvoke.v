From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReferenceWrappers SlotTpCallFrame.

Local Open Scope string_scope.

(* CPython passes self explicitly only for the unbound method case.
   An ordinary descriptor getter may return any callable, including
   a bound method or an alias of one of the inputs. *)
Definition st_apply e (unbound : bool) (t m p a k : loc) :=
  if unbound then Call (Val (st_prepend e)) [Val t; Val m; Val p; Val a; Val k]
  else Call (Val (st_invoke e)) [Val t; Val m; Val a; Val k].

Section Invoke.
  Context `{!refinedcG Σ}.

  Definition st_application e unbound t m p a k (Φ : val -> iProp Σ) :=
    (WP st_apply e unbound t m p a k {{ r, ⌜is_Some (val_to_loc r)⌝ ∗
      WP call_ptr (st_dec e) m {{ _, Φ r }} }})%I.

  (* Both exits release the saved method first, including unbound
     descriptors. Reentry may change the world while the exact result
     bytes stay in a private local. *)
  Lemma wps_st_release e f m r q (Φ : val -> iProp Σ) :
    has_layout_loc (st_method f) void* -> val_to_loc r = Some q ->
    st_params f -∗ st_method f ↦ val_of_loc m -∗ st_thread f ↦|void*| -∗
    st_unbound f ↦|it_layout i32| -∗ st_result f ↦|void*| -∗
    WP call_ptr (st_dec e) m {{ _, Φ r }} -∗
    WPs (Val (st_result f) <-{PtrOp} Val r; Goto "#2") {{ st_blocks e f, st_post f Φ }}.
  Proof.
    iIntros (Hm Hv) "Hparams Hm Ht Hu Hr Hdrop".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ q Hv)).
    iIntros (Hr) "Hr". st_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdrop"). iIntros (ignored) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iApply wps_return.
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr". by iFrame.
  Qed.

  Lemma wps_st_invoke e f unbound t m p a k Φ :
    st_layout f -> has_layout_loc (st_thread f) void* -> has_layout_loc (st_method f) void* ->
    st_inputs f p a k -∗ st_thread f ↦ val_of_loc t -∗ st_method f ↦ val_of_loc m -∗
    st_unbound f ↦ i2v (bool_to_Z unbound) i32 -∗ st_result f ↦|void*| -∗
    st_application e unbound t m p a k Φ -∗
    WPs Goto "#1" {{ st_blocks e f, st_post f Φ }}.
  Proof.
    iIntros (Hl Ht Hm) "(Hp & Ha & Hk) Ht Hm Hu Hr Hcall".
    pose proof Hl as (Hp & Ha & Hk & Hu).
    have Hb : val_to_Z (i2v (bool_to_Z unbound) i32) i32 = Some (bool_to_Z unbound)
      by destruct unbound.
    st_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hu Hb with "Hu"). iIntros "Hu".
    iPoseProof (forget_int _ _ _ _ Hu Hb with "Hu") as "Hu".
    iApply (wps_if _ _ _ _ _ _ _ _ Hb).
    destruct unbound;
      st_jump; wps_bind; iApply wp_call_bind; iApply @wp_value; simpl;
      iApply (wp_ptr_local _ _ _ Ht with "Ht"); iIntros "Ht";
      iApply (wp_ptr_local _ _ _ Hm with "Hm"); iIntros "Hm".
    1: iApply (wp_ptr_local _ _ _ Hp with "Hp"); iIntros "Hp".
    all: iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha";
      iApply (wp_ptr_local _ _ _ Hk with "Hk"); iIntros "Hk";
      iApply (wp_wand with "Hcall"); iIntros (r) "[%Hv Hdrop]";
      destruct Hv as [q Hv];
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht";
      iPoseProof (st_forget _ p a k Hl with "[$Hp $Ha $Hk]") as "Hparams";
      by iApply (wps_st_release _ _ _ _ _ _ Hm Hv with "Hparams Hm Ht Hu Hr Hdrop").
  Qed.
End Invoke.
