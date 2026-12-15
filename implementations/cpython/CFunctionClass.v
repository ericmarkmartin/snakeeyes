From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import BufferFlags CFunctionNewCode CFunctionFrame CFunctionSwitch.
Local Open Scope string_scope.

Definition class_bit c : Z := if c is DefiningClass then 512 else 0.
Definition method_kind c := if c is DefiningClass then "#3" else "#10".
Definition class_branch c (p : loc) :=
  if c is DefiningClass then if bool_decide (p = NULL_loc) then "#8" else "#4"
  else if bool_decide (p ≠ NULL_loc) then "#14" else "#11".

(* The second mask tests just the defining-class bit from the switch.
   Binding bits such as METH_STATIC cannot affect the result. *)
Lemma class_flag flags c :
  convention_of flags = Some c -> Z.land flags 512 = class_bit c.
Proof.
  have Hmask : Z.land flags 512 = Z.land (Z.land flags 655) 512 by rewrite -Z.land_assoc.
  rewrite Hmask /convention_of.
  set key := Z.land flags 655. clearbody key. destruct key as [|p|]; try discriminate.
  repeat match goal with
  | |- context [match ?p with xH => _ | xO _ => _ | xI _ => _ end] =>
      destruct p; try discriminate
  end; by intros [= <-].
Qed.

Section Class.
  Context `{!refinedcG Σ}.

  Lemma wp_null_left p (Φ : val -> iProp Σ) :
    wp_if_precond p -∗ Φ (i2v (bool_to_Z (bool_decide (p = NULL_loc))) i32) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val NULL_loc) (Val p) {{ Φ }}.
  Proof.
    iIntros "Hp HΦ".
    iApply (wp_binop_det (i2v (bool_to_Z (bool_decide (p = NULL_loc))) i32)).
    iIntros (σ) "Hσ".
    iDestruct (wp_if_precond_heap_loc_eq with "Hp Hσ") as %Heq.
    rewrite heap_loc_eq_symmetric in Heq.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first. { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc _ = _). revert select (val_to_loc _ = _).
      rewrite !val_to_of_loc. intros [= <-] [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite Heq. intros [= <-].
      revert select (val_of_Z _ _ _ = _). rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [apply val_to_of_loc|apply val_to_of_loc|exact Heq|done|apply val_of_Z_bool].
  Qed.

  Lemma wps_method_kind {Fn} e frame a (d : method_def Fn) c Φ :
    method_layout frame -> convention_of (method_flags d) = Some c ->
    method_stack frame a None None (Some (vector_entry e c)) -∗
    method_flags_cell (arg_def a) d -∗
    (method_stack frame a None (Some NULL_loc) (Some (vector_entry e c)) -∗
      WPs Goto (method_kind c) {{ method_blocks e frame, Φ }}) -∗
    WPs Goto "#1" {{ method_blocks e frame, Φ }}.
  Proof.
    iIntros (Hl Hkind) "(Hparams & Hom & Hop & Hvec) Hflags Hnext".
    method_jump. wps_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hop"); first apply val_of_loc_n_length.
    iIntros (Hop) "Hop". wps_bind.
    iApply (read_method_mask _ _ _ (Val (i2v 512 i32)) 512 _ Hl with "[] Hparams Hflags").
    { iIntros "!>" (Ψ) "HΨ". iApply @wp_value. by iApply "HΨ". }
    iIntros (v Hv) "Hparams _". rewrite (class_flag _ _ Hkind) in Hv.
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iPoseProof ("Hnext" with "[$Hparams $Hom $Hop $Hvec]") as "Hnext"; first done.
    by destruct c.
  Qed.

  Lemma wps_require_class e frame a vector Φ :
    method_layout frame -> wp_if_precond (arg_class a) -∗
    method_stack frame a None (Some NULL_loc) vector -∗
    (method_stack frame a None (Some NULL_loc) vector -∗
      WPs Goto (if bool_decide (arg_class a = NULL_loc) then "#8" else "#4")
        {{ method_blocks e frame, Φ }}) -∗
    WPs Goto "#3" {{ method_blocks e frame, Φ }}.
  Proof.
    iIntros ((_ & _ & _ & Hc)) "Htest [(Ha & Hb & Hm & Hc) Hlocals] Hnext".
    method_jump. wps_bind. iApply wp_left_operand. iApply wp_cast_int_null; first done. iNext.
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_null_left with "Htest").
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iPoseProof ("Hnext" with "[$Ha $Hb $Hm $Hc $Hlocals]") as "Hnext".
    destruct (bool_decide (arg_class a = NULL_loc)); first done. method_jump. done.
  Qed.

  Lemma wps_forbid_class e frame a vector Φ :
    method_layout frame -> wp_if_precond (arg_class a) -∗
    method_stack frame a None (Some NULL_loc) vector -∗
    (method_stack frame a None (Some NULL_loc) vector -∗
      WPs Goto (if bool_decide (arg_class a ≠ NULL_loc) then "#14" else "#11")
        {{ method_blocks e frame, Φ }}) -∗
    WPs Goto "#10" {{ method_blocks e frame, Φ }}.
  Proof.
    iIntros ((_ & _ & _ & Hc)) "Htest [(Ha & Hb & Hm & Hc) Hlocals] Hnext".
    method_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "Htest").
    iPoseProof ("Hnext" with "[$Ha $Hb $Hm $Hc $Hlocals]") as "Hnext".
    destruct (bool_decide (arg_class a ≠ NULL_loc)); first done. method_jump. done.
  Qed.

  Lemma wps_method_class e frame a c Φ :
    method_layout frame -> wp_if_precond (arg_class a) -∗
    method_stack frame a None (Some NULL_loc) (Some (vector_entry e c)) -∗
    (method_stack frame a None (Some NULL_loc) (Some (vector_entry e c)) -∗
      WPs Goto (class_branch c (arg_class a)) {{ method_blocks e frame, Φ }}) -∗
    WPs Goto (method_kind c) {{ method_blocks e frame, Φ }}.
  Proof.
    destruct c; first [apply wps_forbid_class|apply wps_require_class].
  Qed.
End Class.
