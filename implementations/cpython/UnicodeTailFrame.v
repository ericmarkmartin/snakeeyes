From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeTailCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record ut_symbols := UTSymbols {
  ut_data : loc; ut_length : loc; ut_read : loc; ut_compare : loc; ut_kind : loc
}.

Definition ut_body e :=
  impl_tailmatch (ut_data e) (ut_length e) (ut_read e) (ut_compare e) (ut_kind e).

Record ut_frame := UTFrame {
  ut_self : loc; ut_sub : loc; ut_low : loc; ut_high : loc; ut_direction : loc;
  ut_index : loc; ut_rdata : loc; ut_rkind : loc; ut_ldata : loc;
  ut_last : loc; ut_lkind : loc; ut_pos : loc
}.

Definition ut_blocks e f :=
  subst_stmt [("self", val_of_loc (ut_self f)); ("substring", val_of_loc (ut_sub f));
    ("start", val_of_loc (ut_low f)); ("end", val_of_loc (ut_high f));
    ("direction", val_of_loc (ut_direction f)); ("i", val_of_loc (ut_index f));
    ("data_sub", val_of_loc (ut_rdata f)); ("kind_sub", val_of_loc (ut_rkind f));
    ("data_self", val_of_loc (ut_ldata f)); ("end_sub", val_of_loc (ut_last f));
    ("kind_self", val_of_loc (ut_lkind f)); ("offset", val_of_loc (ut_pos f))]
    <$> f_code (ut_body e).

Ltac ut_jump :=
  iApply wps_goto; [by rewrite /ut_blocks lookup_fmap|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ut_args f p q i j dir :=
    (pointer_word (ut_self f) p ∗ pointer_word (ut_sub f) q ∗
      integer_field (ut_low f) i64 i ∗ integer_field (ut_high f) i64 j ∗
      integer_field (ut_direction f) i32 dir)%I.

  Definition ut_locals f :=
    (ut_index f ↦|it_layout i64| ∗ ut_rdata f ↦|void*| ∗ ut_rkind f ↦|it_layout i32| ∗
      ut_ldata f ↦|void*| ∗ ut_last f ↦|it_layout i64| ∗ ut_lkind f ↦|it_layout i32| ∗
      ut_pos f ↦|it_layout i64|)%I.

  Definition ut_post f Φ v :=
    (ut_self f ↦|void*| ∗ ut_sub f ↦|void*| ∗ ut_low f ↦|it_layout i64| ∗
      ut_high f ↦|it_layout i64| ∗ ut_direction f ↦|it_layout i32| ∗ ut_locals f ∗ Φ v)%I.

  Lemma ut_finish f p q i j dir Φ v :
    ut_args f p q i j dir -∗ ut_locals f -∗ Φ v -∗ ut_post f Φ v.
  Proof.
    iIntros "(Hp & Hq & Hi & Hj & Hd) Hlocals Hout".
    iDestruct (forget_word with "Hp") as "Hp". iDestruct (forget_word with "Hq") as "Hq".
    iDestruct (forget_integer with "Hi") as "Hi". iDestruct (forget_integer with "Hj") as "Hj".
    iDestruct (forget_integer with "Hd") as "Hd". by iFrame.
  Qed.

  Lemma wp_ut_frame api e p q iv jv dv i j dir Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z dv i32 = Some dir ->
    fntbl_entry api (ut_body e) -∗
    (∀ f, ut_args f p q i j dir -∗ ut_locals f -∗
      WPs Goto "#0" {{ ut_blocks e f, ut_post f Φ }}) -∗
    WP search_expr api (p,q,iv,jv,dv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj Hd) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q; iv; jv; dv] with "Hapi").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; first exact (val_to_Z_length _ _ _ Hj).
      constructor; [exact (val_to_Z_length _ _ _ Hd)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|l ? more ? Hl Hmore]; subst.
      inversion Hmore as [|r ? extra ? Hr Hextra]; subst.
      inversion Hextra as [|k ? last ? Hk Hlast]; subst. inversion Hlast; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|idx [|u [|v [|w [|z [|y [|o [|? ?]]]]]]]]; try discriminate.
      set f := UTFrame a b l r k idx u v w z y o.
      iDestruct "Hargs" as "(Ha & Hb & Hl & Hr & Hk & _)".
      iDestruct "Hlocals" as "(Hi & Hu & Hv & Hw & Hz & Hy & Ho & _)".
      iExists (ut_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[Ha Hb Hl Hr Hk] [Hi Hu Hv Hw Hz Hy Ho]"); last by iFrame.
        iSplitL "Ha"; first by iFrame. iSplitL "Hb"; first by iFrame.
        iSplitL "Hl". { iSplit; first done. iExists iv. by iFrame. }
        iSplitL "Hr". { iSplit; first done. iExists jv. by iFrame. }
        iSplit; first done. iExists dv. by iFrame.
      + iIntros (x) "(Ha & Hb & Hl & Hr & Hk & (Hi & Hu & Hv & Hw & Hz & Hy & Ho) & Hout)".
        simpl. by iFrame.
  Qed.
End Frame.
