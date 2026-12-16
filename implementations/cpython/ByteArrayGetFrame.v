From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell
  ByteArrayViewCode ByteArrayView.

Local Open Scope string_scope.

Record array_get_env := ArrayGetEnv {
  ba_empty : loc; ba_size : loc; ba_start : loc; ba_fill : loc;
  ba_error : loc; ba_null : loc; ba_set : loc
}.

Definition array_get_body e :=
  impl_bytearray_getbuffer (ba_error e) (ba_null e) (ba_fill e)
    (ba_start e) (ba_set e) (ba_size e).

Definition array_get_blocks e (a b c d : loc) :=
  subst_stmt [("obj",val_of_loc a); ("view",val_of_loc b);
    ("flags",val_of_loc c); ("ptr",val_of_loc d)] <$> f_code (array_get_body e).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition array_get_post a b c d (Φ : val -> iProp Σ) v :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|it_layout i32| ∗ d ↦|void*| ∗ Φ v)%I.

  Lemma wp_array_get_frame api e h p v flags (Φ : val -> iProp Σ) :
    int_value v flags -> fntbl_entry api (array_get_body e) -∗
    (∀ a b c d, pointer_word a h -∗ pointer_word b p -∗
      ⌜has_layout_loc c (it_layout i32)⌝ -∗ c ↦ v -∗ d ↦|void*| -∗
      WPs Goto "#0" {{ array_get_blocks e a b c d, array_get_post a b c d Φ }}) -∗
    WP get_call api (h,p,v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h;val_of_loc p;v] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst. inversion H3; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|d [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Hd _]".
      iExists (array_get_post a b c d Φ). iSplitL.
      + by iApply ("Hbody" with "[$Ha] [$Hb] [] Hc Hd").
      + iIntros (u) "(Ha & Hb & Hc & Hd & Hout)". simpl. by iFrame.
  Qed.
End Frame.
