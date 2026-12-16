From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells BytesWriterCode BytesWriterRow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record prepare_env := PrepareEnv {
  pe_nomem : loc; pe_drop : loc; pe_resize : loc
}.

Definition prepare_body e :=
  impl__PyBytesWriter_Prepare (pe_nomem e) (pe_drop e) (pe_resize e).

Definition prepare_blocks e (a b c d : loc) :=
  subst_stmt [("writer", val_of_loc a); ("str", val_of_loc b);
    ("size", val_of_loc c); ("new_min_size", val_of_loc d)] <$> f_code (prepare_body e).

Definition prepare_call (api wr p : loc) (v : val) := Call (Val api) [Val wr; Val p; Val v].

Section Prepare.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition prepare_post a b c d Φ r :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|it_layout i64| ∗ d ↦|it_layout i64| ∗ Φ r)%I.

  (* _Resize can fail and return NULL. In either case the caller
     writes the new minimum into the writer before returning. *)
  Definition prepare_resized wr total Φ (v : val) :=
    (∃ p, ⌜val_to_loc v = Some p⌝ ∗ (wr +ₗ 16) ↦|it_layout i64| ∗
      (integer_field (wr +ₗ 16) i64 total -∗ Φ v))%I.

  Definition prepare_effect e wr p cap used n Φ :=
    (if bool_decide (used > max_int i64 - n)
     then writer_capacity wr cap used -∗
       WP Call (Val (pe_nomem e)) [] {{ _, WP call_ptr (pe_drop e) wr {{ _, Φ (val_of_loc NULL_loc) }} }}
     else if bool_decide (used + n > cap)
     then ∀ v, ⌜val_to_Z v i64 = Some (used + n)%Z⌝ -∗ writer_capacity wr cap used -∗
       WP prepare_call (pe_resize e) wr p v {{ prepare_resized wr (used + n) Φ }}
     else writer_capacity wr cap (used + n) -∗ Φ (val_of_loc p))%I.

  Lemma wp_prepare_frame api e wr p v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry api (prepare_body e) -∗
    (∀ a b c d, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc wr -∗
      pointer_word b p -∗ integer_field c i64 n -∗ d ↦|it_layout i64| -∗
      WPs Goto "#0" {{ prepare_blocks e a b c d, prepare_post a b c d Φ }}) -∗
    WP prepare_call api wr p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc wr; val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst. inversion Hmore; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hsize.
      destruct locals as [|d [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Hd _]".
      iExists (prepare_post a b c d Φ). iSplitL.
      + iApply ("Hbody" with "[] Ha [$Hb] [Hc] Hd"); [done|done|].
        iSplit; first done. iExists v. by iFrame.
      + iIntros (r) "(Ha & Hb & Hc & Hd & Hpost)". simpl. by iFrame.
  Qed.
End Prepare.
