From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Indexed.
From SnakeEyes.CPython Require Import IndexedFrame InitFrame InitWrapper ObjectNewCode.

Local Open Scope string_scope.

Record object_new_env := ObjectNewEnv {
  on_size : loc;
  on_malloc : loc;
  on_init : init_env
}.

Definition object_new_body e :=
  impl__PyObject_New (report_oom (on_init e)) (on_malloc e)
    (init_fixed (on_init e)) (on_size e).

Definition object_new_var_body e :=
  impl__PyObject_NewVar (report_oom (on_init e)) (on_malloc e)
    (init_variable (on_init e)) (on_size e).

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : loc -> iProp Σ).

  Definition object_new_post Q (v : val) := (∃ p, ⌜val_to_loc v = Some p⌝ ∗ Q p)%I.

  Definition object_new_size e t i Q (v : val) :=
    (⌜is_Some (val_to_Z v u64)⌝ ∗ WP Call (Val (on_malloc e)) [Val v] {{ r,
      ∃ p, ⌜val_to_loc r = Some p⌝ ∗ init_request (on_init e) i p t (Q p) }})%I.

  Lemma wp_fixed_request e api t Q :
    fntbl_entry api (object_new_body e) -∗
    WP call_ptr (on_size e) t {{ object_new_size e t None Q }} -∗
    WP call_ptr api t {{ object_new_post Q }}.
  Proof.
    iIntros "Hapi Hsize".
    iApply (wp_one_local "tp" "op" with "Hapi"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". iApply wps_goto; first done. iNext.
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hsize"). iIntros (size) "[_ Hmalloc]".
    iApply (wp_wand with "Hmalloc"). iIntros (r) "(%p & %Hr & Hinit)".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hm"); first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
    iIntros (Hm) "Hm".
    iPoseProof (wps_init_tail (on_init e) None m a NULL_loc
      (local_blocks (object_new_body e) "tp" "op" a m) r p t (Q p)
      eq_refl eq_refl eq_refl Hm Ha Hr ltac:(done) with "Hm Ha [] Hinit") as "Htail"; first done.
    iApply (wps_wand with "Htail"). iIntros (v) "(Hm & Ha & _ & Hout)".
    iFrame "Ha Hm". by iExists p.
  Qed.

  Lemma wp_variable_request e api t iv n Q :
    val_to_Z iv i64 = Some n -> fntbl_entry api (object_new_var_body e) -∗
    WP call_index (on_size e) t iv {{ object_new_size e t (Some (iv,n)) Q }} -∗
    WP call_index api t iv {{ object_new_post Q }}.
  Proof.
    iIntros (Hi) "Hapi Hsize".
    iApply (wp_indexed_frame (object_new_var_body e) "tp" "nitems" _ _ _ _ _
      eq_refl eq_refl Hi with "Hapi"). iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|s [|m [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hs & Hm & _)".
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hsize"). iIntros (size) "[%Hsize Hmalloc]". destruct Hsize as [k Hsize].
    iApply (wps_store _ _ _ (IntOp u64) with "Hs"); first exact (val_to_Z_length _ _ _ Hsize).
    iIntros (Hs) "Hs". wps_bind. iApply wp_operand. iApply wp_call_bind.
    iApply @wp_value. simpl. iApply (wp_int_local _ _ _ _ _ Hs Hsize with "Hs"). iIntros "Hs".
    iApply (wp_wand with "Hmalloc"). iIntros (r) "(%p & %Hr & Hinit)".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hm"); first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
    iIntros (Hm) "Hm".
    iPoseProof (wps_init_tail (on_init e) (Some (iv,n)) m a b
      (indexed_blocks (object_new_var_body e) "tp" "nitems" a b [s;m]) r p t (Q p)
      eq_refl eq_refl eq_refl Hm Ha Hr Hi with "Hm Ha [$Hb] Hinit") as "Htail"; first done.
    iApply (wps_wand with "Htail"). iIntros (v) "(Hm & Ha & Hb & Hout)".
    iPoseProof (forget_int _ _ _ _ Hs Hsize with "Hs") as "Hs".
    rewrite /indexed_post /indexed_locals /=. iFrame "Ha Hb Hs Hm". by iExists p.
  Qed.
End Allocate.
