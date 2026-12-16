From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack PointerArray.
From SnakeEyes.CPython Require Import TupleSlots TupleArrayFrame TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition tuple_new_body a :=
  impl_PyTuple_New (ta_track a) (ta_alloc a) (ta_empty a).

Record tuple_frame := TupleFrame {
  tn_size : loc; tn_index : loc; tn_tuple : loc
}.

Definition tuple_new_blocks a f :=
  subst_stmt [("size", val_of_loc (tn_size f)); ("i", val_of_loc (tn_index f));
              ("op", val_of_loc (tn_tuple f))] <$> f_code (tuple_new_body a).

Ltac tuple_new_jump :=
  iApply wps_goto; [rewrite /tuple_new_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition tuple_new_post f Φ v :=
    (tn_size f ↦|it_layout i64| ∗ tn_index f ↦|it_layout i64| ∗ tn_tuple f ↦|void*| ∗ Φ v)%I.

  Lemma wp_tuple_new_frame a api iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (tuple_new_body a) -∗
    (∀ f, ⌜has_layout_loc (tn_size f) (it_layout i64)⌝ -∗
      tn_size f ↦ iv -∗ tn_index f ↦|it_layout i64| -∗ tn_tuple f ↦|void*| -∗
      WPs Goto "#0" {{ tuple_new_blocks a f, tuple_new_post f Φ }}) -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hiv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hiv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate.
      inversion Hlayout as [|s ? tail ? Hs Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Hs _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      set f := TupleFrame s b c. iExists (tuple_new_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] Hs Hb Hc").
      + iIntros (v) "(Hs & Hb & Hc & HΦ)". by iFrame.
  Qed.

  Definition tuple_cleared p n :=
    pointer_array (tuple_start p) 1 (repeat NULL_loc (Z.to_nat n)).

  (* A fresh nonempty tuple arrives untracked. The caller of this rule
     must supply the tracker's metadata, independently of the slot cells. *)
  Definition tuple_initialized a n Φ v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ Φ v) ∨
      (∃ p, ⌜v = val_of_loc p ∧ 0 < n⌝ ∗
        loc_in_bounds p (ly_size struct_tupleobject) ∗
        inline_space (tuple_start p) (Z.to_nat n) ∗
        (tuple_cleared p n -∗ WP call_ptr (ta_track a) p {{ _, Φ v }})))%I.
End Frame.
