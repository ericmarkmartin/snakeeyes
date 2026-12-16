From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UTF8FillFrame
  UTF8FillEncode BytesWriter Latin1EncoderCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition latin_body e w :=
  impl_ucs1lib_utf8_encoder (fe_nomem e) (we_alloc w) (we_init w).

Record latin_frame := LatinFrame {
  lf_writer : loc; lf_string : loc; lf_data : loc; lf_size : loc;
  lf_handler : loc; lf_errors : loc; lf_index : loc; lf_char : loc;
  lf_previous : loc; lf_max : loc; lf_cursor : loc
}.

Definition latin_blocks e w f :=
  let fn := latin_body e w in
  let slots := [lf_writer f; lf_string f; lf_data f; lf_size f; lf_handler f;
    lf_errors f; lf_index f; lf_char f; lf_previous f; lf_max f; lf_cursor f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Ltac latin_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition latin_scratch f :=
    (lf_index f ↦|it_layout i64| ∗ lf_char f ↦|it_layout u32| ∗
      lf_previous f ↦|void*| ∗ lf_cursor f ↦|void*|)%I.

  Definition latin_post f (Φ : val -> iProp Σ) v :=
    (lf_writer f ↦|void*| ∗ lf_data f ↦|void*| ∗ lf_size f ↦|it_layout i64| ∗
      lf_max f ↦|it_layout i64| ∗ latin_scratch f ∗ Φ v)%I.

  (* This particular encoder never consults the object, error mode or
     error string. Their stack slots remain private to the frame. *)
  Lemma wp_latin_frame e w wr h d nv n (Φ : val -> iProp Σ) :
    val_to_Z nv i64 = Some n ->
    fntbl_entry (fe_encode1 e) (latin_body e w) -∗
    (∀ f, pointer_word (lf_writer f) wr -∗ pointer_word (lf_data f) d -∗
      integer_field (lf_size f) i64 n -∗ lf_max f ↦|it_layout i64| -∗ latin_scratch f -∗
      WPs Goto "#0" {{ latin_blocks e w f, latin_post f Φ }}) -∗
    WP encode_to e ByteWidth wr h d nv {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc (fe_encode1 e))
      [val_of_loc wr; val_of_loc h; val_of_loc d; nv; i2v 1 u32; val_of_loc NULL_loc] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; first done. constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? as1 ? Ha H1]; subst.
      inversion H1 as [|b ? as2 ? Hb H2]; subst.
      inversion H2 as [|c ? as3 ? Hc H3]; subst.
      inversion H3 as [|r ? as4 ? Hr H4]; subst.
      inversion H4 as [|u ? as5 ? Hu H5]; subst.
      inversion H5 as [|v ? as6 ? Hvl H6]; subst. inversion H6; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|k [|t [|m [|p [|? ?]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hr & Hu & Hv & _)".
      iDestruct "Hlocals" as "(Hi & Hk & Ht & Hm & Hp & _)".
      set f := LatinFrame a b c r u v i k t m p.
      iExists (latin_post f Φ). iSplitR "Hb Hu Hv".
      + iApply ("Hbody" $! f with "[$Ha] [$Hc] [Hr] Hm [Hi Hk Ht Hp]"); [done|done| |].
        * iSplit; first done. iExists nv. by iFrame.
        * rewrite /latin_scratch /f /=. by iFrame.
      + iIntros (res) "(Ha & Hc & Hr & Hm & (Hi & Hk & Ht & Hp) & Hpost)".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iPoseProof (forget_int _ u32 _ 1 Hu with "Hu") as "Hu"; first done.
        iPoseProof (forget_pointer _ _ Hvl with "Hv") as "Hv".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
