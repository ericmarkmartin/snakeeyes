From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields SequenceCheck BufferFlags
  CFunctionNewCode CFunctionFrame.

Local Open Scope string_scope.

Definition method_indices : gmap Z nat :=
  <[1%Z := 0%nat]> (<[3%Z := 1%nat]> (<[128%Z := 2%nat]> (<[130%Z := 3%nat]>
    (<[4%Z := 4%nat]> (<[8%Z := 5%nat]> (<[642%Z := 6%nat]> ∅)))))).

Definition method_targets :=
  [Goto "#16"; Goto "#17"; Goto "#18"; Goto "#19"; Goto "#20"; Goto "#21"; Goto "#22"].

Definition selected_case c :=
  match c with
  | VarArgs => "#16" | VarKeywords => "#17"
  | FastArgs => "#18" | FastKeywords => "#19"
  | NoArgs => "#20" | OneArg => "#21" | DefiningClass => "#22"
  end.

Definition switch_label flags := default "#23" (selected_case <$> convention_of flags).

Lemma method_index_valid key i :
  method_indices !! key = Some i -> is_Some (method_targets !! i).
Proof.
  rewrite /method_indices !lookup_insert lookup_empty.
  repeat case_decide; try discriminate; intros [= <-]; by eexists.
Qed.

Lemma method_index_result flags :
  default (Goto "#23") (i ← method_indices !! Z.land flags 655; method_targets !! i) =
    Goto (switch_label flags).
Proof.
  rewrite /method_indices !lookup_insert lookup_empty /switch_label /convention_of.
  set key := Z.land flags 655. clearbody key.
  repeat case_decide; subst; try done.
  destruct key as [|p|]; try done.
  repeat match goal with
  | |- context [match ?p with xH => _ | xO _ => _ | xI _ => _ end] =>
      destruct p; try done; try congruence
  end.
Qed.

Definition mask_or e n := BinOp OrOp (IntOp i32) (IntOp i32) e (Val (i2v n i32)).
Definition method_mask :=
  mask_or (mask_or (mask_or (mask_or (mask_or (Val (i2v 1 i32)) 128) 4) 8) 2) 512.

Section Switch.
  Context `{!refinedcG Σ}.

  Lemma read_mask_or e n mask :
    val_to_Z (i2v n i32) i32 = Some n ->
    read_mask e mask -∗ read_mask (mask_or e n) (Z.lor mask n).
  Proof.
    iIntros (Hn) "#Hmask !>". iIntros (Φ) "HΦ".
    rewrite /mask_or. iApply wp_left_operand. iApply "Hmask". iIntros (v Hv).
    iApply (wp_int_arithop _ _ _ _ mask n (Z.lor mask n)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma read_method_constant : ⊢ read_mask method_mask 655.
  Proof.
    iAssert (read_mask (Val (i2v 1 i32)) 1) as "#Hone".
    { iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ". }
    iPoseProof (read_mask_or _ 128 _ eq_refl with "Hone") as "#Hfast".
    iPoseProof (read_mask_or _ 4 _ eq_refl with "Hfast") as "#Hno".
    iPoseProof (read_mask_or _ 8 _ eq_refl with "Hno") as "#Honearg".
    iPoseProof (read_mask_or _ 2 _ eq_refl with "Honearg") as "#Hkeywords".
    by iApply (read_mask_or _ 512 _ eq_refl with "Hkeywords").
  Qed.

  Context {Fn : Type}.

  Definition masked_flags frame mask :=
    BinOp AndOp (IntOp i32) (IntOp i32)
      (use{IntOp i32} ((!{PtrOp} (Val (arg_def (parameters frame)))) at{struct_methoddef} "ml_flags"))%E
      mask.

  Lemma read_method_mask frame a (d : method_def Fn) e n (Φ : val -> iProp Σ) :
    method_layout frame -> read_mask e n -∗ method_parameters frame a -∗
    method_flags_cell (arg_def a) d -∗
    (∀ v, ⌜val_to_Z v i32 = Some (Z.land (method_flags d) n)⌝ -∗
      method_parameters frame a -∗ method_flags_cell (arg_def a) d -∗ Φ v) -∗
    WP masked_flags frame e {{ Φ }}.
  Proof.
    iIntros ([Ha _]) "#Hmask [Ha Hparams] Hflags HΦ".
    rewrite /masked_flags. iApply wp_left_operand.
    iPoseProof (read_local _ (arg_def a) Ha) as "#Hdef".
    iApply (read_int_field _ _ _ struct_methoddef "ml_flags" i32 _ _ ltac:(by eexists)
      with "Hdef Ha Hflags").
    iIntros (v Hv) "Ha Hflags". iApply wp_right_operand.
    iApply "Hmask". iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ (method_flags d) n (Z.land (method_flags d) n));
      [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("HΦ" with "[] [$Ha $Hparams] Hflags").
    iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wps_method_switch e frame a (d : method_def Fn) Φ :
    method_layout frame ->
    method_stack frame a None None None -∗ method_flags_cell (arg_def a) d -∗
    (method_stack frame a None None None -∗ method_flags_cell (arg_def a) d -∗
      WPs Goto (switch_label (method_flags d)) {{ method_blocks e frame, Φ }}) -∗
    WPs Goto "#0" {{ method_blocks e frame, Φ }}.
  Proof.
    iIntros (Hl) "[Hparams Hlocals] Hflags Hnext". method_jump. wps_bind.
    iApply (read_method_mask _ _ _ method_mask 655 _ Hl with "[] Hparams Hflags");
      first iApply read_method_constant.
    iIntros (v Hv) "Hparams Hflags".
    iApply (wps_switch _ _ _ _ method_targets (Goto "#23") method_indices _ Hv);
      first apply method_index_valid.
    rewrite method_index_result. by iApply ("Hnext" with "[$Hparams $Hlocals] Hflags").
  Qed.

  (* The two VARARGS cases share the store of a null vectorcall slot.
     Case 1 reaches that store by falling through into case 3. *)
  Definition vector_case c := if c is VarArgs then "#17" else selected_case c.

  Lemma vector_block e frame c :
    method_blocks e frame !! vector_case c =
    Some ((Val (temporary_vector frame)) <-{ PtrOp } (Val (vector_entry e c)); Goto "#1")%E.
  Proof. by destruct c. Qed.

  Lemma wps_install_vector e frame a c Φ :
    method_stack frame a None None None -∗
    (method_stack frame a None None (Some (vector_entry e c)) -∗
      WPs Goto "#1" {{ method_blocks e frame, Φ }}) -∗
    WPs Goto (selected_case c) {{ method_blocks e frame, Φ }}.
  Proof.
    iIntros "(Hparams & Hom & Hop & Hvec) Hnext".
    iAssert (WPs Goto (vector_case c) {{ method_blocks e frame, Φ }})%I with "[-]" as "Hstore".
    { iApply wps_goto; first apply vector_block. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hvec"); first apply val_of_loc_n_length.
      iIntros (Hvec) "Hvec". iApply ("Hnext" with "[$Hparams $Hom $Hop $Hvec]"). done. }
    destruct c; try done. iApply wps_goto; first done. iNext. done.
  Qed.
End Switch.
