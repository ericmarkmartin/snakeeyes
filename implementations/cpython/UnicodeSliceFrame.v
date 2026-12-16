From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Slices Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeSized UnicodeSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record ul_symbols := ULSymbols {
  ul_error : loc; ul_message : loc; ul_set : loc;
  ul_data : loc; ul_from_kind : loc; ul_length : loc; ul_ascii : loc;
  ul_from_ascii : loc; ul_kind : loc; ul_empty : loc; ul_same : loc
}.

Definition ul_body e :=
  impl_PyUnicode_Substring (ul_error e) (ul_message e) (ul_set e)
    (ul_data e) (ul_from_kind e) (ul_length e) (ul_ascii e)
    (ul_from_ascii e) (ul_kind e) (ul_empty e) (ul_same e).

Definition ul_index_error e := text_set (ul_set e) (ul_error e) (ul_message e).

Record ul_frame := ULFrame {
  ul_self : loc; ul_low : loc; ul_high : loc;
  ul_width : loc; ul_buffer : loc; ul_size : loc
}.

Definition ul_blocks e f :=
  subst_stmt [("self", val_of_loc (ul_self f)); ("start", val_of_loc (ul_low f));
    ("end", val_of_loc (ul_high f)); ("kind", val_of_loc (ul_width f));
    ("data", val_of_loc (ul_buffer f)); ("length", val_of_loc (ul_size f))]
    <$> f_code (ul_body e).

Ltac ul_jump :=
  iApply wps_goto; [by rewrite /ul_blocks lookup_fmap|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ul_fields f i j n :=
    (integer_field (ul_low f) i64 i ∗ integer_field (ul_high f) i64 j ∗
      integer_field (ul_size f) i64 n)%I.

  Definition ul_locals f :=
    (ul_width f ↦|it_layout i32| ∗ ul_buffer f ↦|void*|)%I.

  Definition ul_post f Φ v :=
    (ul_self f ↦|void*| ∗ ul_low f ↦|it_layout i64| ∗ ul_high f ↦|it_layout i64| ∗
      ul_locals f ∗ ul_size f ↦|it_layout i64| ∗ Φ v)%I.

  Lemma ul_finish f p i j n Φ v :
    pointer_word (ul_self f) p -∗ ul_fields f i j n -∗ ul_locals f -∗
    Φ v -∗ ul_post f Φ v.
  Proof.
    iIntros "Hp (Hi & Hj & Hn) Hlocals Hout".
    iDestruct (forget_word with "Hp") as "Hp".
    iDestruct (forget_integer with "Hi") as "Hi".
    iDestruct (forget_integer with "Hj") as "Hj".
    iDestruct (forget_integer with "Hn") as "Hn". by iFrame.
  Qed.

  Lemma wp_ul_frame api e p iv jv i j Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry api (ul_body e) -∗
    (∀ f, pointer_word (ul_self f) p -∗ integer_field (ul_low f) i64 i -∗
      integer_field (ul_high f) i64 j -∗ ul_locals f -∗ ul_size f ↦|it_layout i64| -∗
      WPs Goto "#0" {{ ul_blocks e f, ul_post f Φ }}) -∗
    WP slice_expr api (p,iv,jv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) (slice_args p iv jv) with "Hapi").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; [exact (val_to_Z_length _ _ _ Hj)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst. inversion Hmore; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|d [|n [|? ?]]]]; try discriminate.
      set f := ULFrame a b c k d n.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hk & Hd & Hn & _)".
      iExists (ul_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[$Ha] [Hb] [Hc] [$Hk $Hd] Hn"); first done.
        * iSplit; first done. iExists iv. by iFrame.
        * iSplit; first done. iExists jv. by iFrame.
      + iIntros (v) "(Ha & Hb & Hc & [Hk Hd] & Hn & Hout)". simpl. by iFrame.
  Qed.
End Frame.
