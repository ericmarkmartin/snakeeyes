From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Branch VectorCount.
From SnakeEyes.CPython Require Import TruthOps VectorCountCode.

Local Open Scope string_scope.

(* Keep inversion symbolic so reduction need not normalize the
   64-bit mask in the hypotheses of unrelated constructors. *)
Lemma unsigned_complement it n v out :
  it_signed it = false -> val_to_Z v it = Some n ->
  val_of_Z (Z_lunot (bits_per_int it) n) it None = Some out ->
  ∀ σ r, eval_un_op NotIntOp (IntOp it) σ v r <-> r = out.
Proof.
  intros Hu Hv Hout σ r. split.
  - intros H. inversion H; subst. match goal with
      | H' : val_of_Z (if it_signed _ then _ else _) _ _ = _ |- _ =>
          rewrite Hu in H'; congruence
      end.
  - intros ->. eapply NotIntOpI; [exact Hv|by rewrite Hu].
Qed.

Section Count.
  Context `{!refinedcG Σ}.

  Lemma wp_offset_complement v (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some offset_bit ->
    ▷ Φ (i2v (Z.ones 63) u64) -∗ WP UnOp NotIntOp (IntOp u64) (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv) "HΦ". iApply (wp_unop_det_pure (i2v (Z.ones 63) u64)); last done.
    have Hmask : val_of_Z (Z_lunot (bits_per_int u64) offset_bit) u64 None =
      Some (i2v (Z.ones 63) u64) by done.
    exact (unsigned_complement u64 _ _ _ eq_refl Hv Hmask).
  Qed.

  (* Evaluate the unmodified 8 * sizeof(size_t) - 1, including
     integer promotions and the conversion back to size_t. *)
  Definition vector_offset_expr :=
    (BinOp ShlOp (IntOp u64) (IntOp u64)
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32))
      (UnOp (CastOp (IntOp u64)) (IntOp size_t)
        (BinOp SubOp (IntOp size_t) (IntOp size_t)
          (BinOp MulOp (IntOp size_t) (IntOp size_t)
            (UnOp (CastOp (IntOp size_t)) (IntOp i32) (i2v 8 i32))
            (i2v (it_layout u64).(ly_size) size_t))
          (UnOp (CastOp (IntOp size_t)) (IntOp i32) (i2v 1 i32))))).

  Lemma wp_vector_offset (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v u64 = Some offset_bit⌝ -∗ Φ v) -∗ WP vector_offset_expr {{ Φ }}.
  Proof.
    iIntros "HΦ". rewrite /vector_offset_expr. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_operand. iApply wp_left_operand. wp_bind.
    iApply (wp_cast_int _ _ (i2v 8 u64) 8); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 8 8 64); [done|done|done|done|].
    iIntros (a Ha). iNext. wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 64 1 63); [by eapply val_to_of_Z|done|done|done|].
    iIntros (b Hb). iNext.
    iApply (wp_integer_cast _ _ 63); [by eapply val_to_of_Z|done|]. iIntros (shift Hshift).
    iApply (wp_int_arithop _ _ _ _ 1 63 offset_bit); [done|done|done|done|].
    iIntros (offset Hoffset). iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z.
  Qed.

  Definition count_mask := UnOp NotIntOp (IntOp u64) vector_offset_expr.

  Lemma wp_count_mask (Φ : val -> iProp Σ) :
    Φ (i2v (Z.ones 63) u64) -∗ WP count_mask {{ Φ }}.
  Proof.
    iIntros "HΦ". rewrite /count_mask. iApply wp_operand. iApply wp_vector_offset.
    iIntros (offset Hoffset). iApply wp_offset_complement; [done|].
    by iNext.
  Qed.

  (* The bitwise operation discards byte provenance. The cast thus
     produces a canonical word, even for a noncanonical input. *)
  Lemma wp_PyVectorcall_NARGS_word helper v raw :
    val_to_Z v size_t = Some raw ->
    fntbl_entry helper impl__PyVectorcall_NARGS -∗
    WP Call (Val helper) [Val v] {{ r, ⌜val_of_Z (nargs raw) ssize_t None = Some r⌝ }}.
  Proof.
    iIntros (Hv) "#Hhelper".
    iApply (wp_call (val_of_loc helper) [v] with "Hhelper").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? l ? Ha Hl]; subst. inversion Hl; subst.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ r, (a ↦|it_layout u64| ∗ ⌜val_of_Z (nargs raw) ssize_t None = Some r⌝)%I).
      iSplitL.
      + iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply wp_operand. iApply wp_left_operand.
        iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
        iApply wp_right_operand. iApply wp_count_mask.
        iApply (wp_int_arithop _ _ _ _ raw (Z.ones 63) (nargs raw)); [done|done|done|done|].
        iIntros (u Hu). iNext.
        have Hrange : nargs raw ∈ ssize_t.
        { have [Hlo Hhi] := nargs_range raw. split; last done.
          exact (Z.le_trans (min_int i64) 0 _ ltac:(done) Hlo). }
        have Hprov : val_to_byte_prov u = None.
        { unfold val_of_Z in Hu. case_bool_decide; last discriminate.
          injection Hu as <-. done. }
        destruct (val_of_Z_is_Some None ssize_t _ Hrange) as [r Hr].
        iApply (wp_cast_int _ _ r (nargs raw)); [by eapply val_to_of_Z|by rewrite Hprov|].
        iNext. iApply wps_return. iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha".
        by iFrame.
      + iIntros (v') "[Ha Hv]". simpl. by iFrame.
  Qed.

  Lemma wp_PyVectorcall_NARGS_inline helper :
    fntbl_entry helper impl__PyVectorcall_NARGS -∗ nargs_api helper.
  Proof.
    iIntros "#Hhelper !>" (v raw Hv).
    iApply (wp_wand with "[Hhelper]").
    { iApply (wp_PyVectorcall_NARGS_word _ _ _ Hv with "Hhelper"). }
    iIntros (r Hr). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Theorem wp_PyVectorcall_NARGS api helper :
    fntbl_entry api (impl_PyVectorcall_NARGS helper) -∗
    fntbl_entry helper impl__PyVectorcall_NARGS -∗ nargs_api api.
  Proof.
    iIntros "#Hapi #Hhelper !>" (v raw Hv).
    iApply (wp_forward [("n", IntOp u64)] api helper [v] with "Hapi").
    - check_forwarder.
    - check_arguments.
    - iPoseProof (wp_PyVectorcall_NARGS_inline with "Hhelper") as "#Hcount".
      by iApply ("Hcount" $! v raw with "[]").
  Qed.
End Count.
