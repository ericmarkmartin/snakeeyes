From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UTF8FillCode.

Local Open Scope string_scope.

Record fill_env := FillEnv {
  fe_bytes : loc; fe_nomem : loc; fe_malloc : loc;
  fe_data : loc; fe_length : loc; fe_set : loc; fe_set_length : loc;
  fe_drop : loc; fe_unreachable : loc; fe_copy : loc; fe_kind : loc;
  fe_encode1 : loc; fe_encode2 : loc; fe_encode4 : loc
}.

Definition fill_body e :=
  impl_unicode_fill_utf8 (fe_bytes e) (fe_nomem e) (fe_malloc e)
    (fe_data e) (fe_length e) (fe_set e) (fe_set_length e)
    (fe_drop e) (fe_unreachable e) (fe_copy e) (fe_kind e)
    (fe_encode1 e) (fe_encode2 e) (fe_encode4 e).

Record fill_frame := FillFrame {
  ff_string : loc; ff_size : loc; ff_end : loc; ff_kind : loc;
  ff_cache : loc; ff_start : loc; ff_data : loc; ff_len : loc; ff_writer : loc
}.

Definition fill_blocks e f :=
  let fn := fill_body e in
  let slots := [ff_string f; ff_size f; ff_end f; ff_kind f; ff_cache f;
    ff_start f; ff_data f; ff_len f; ff_writer f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition writer_slot wr := (wr ↦|layout_of struct_bytes_writer|)%I.

  Definition fill_header_space f :=
    (ff_size f ↦|it_layout i64| ∗ ff_kind f ↦|it_layout i32| ∗ ff_data f ↦|void*|)%I.

  Definition fill_start_space f :=
    (ff_cache f ↦|void*| ∗ ff_start f ↦|void*| ∗ ff_len f ↦|it_layout i64|)%I.

  Definition fill_scratch f :=
    (ff_end f ↦|void*| ∗ fill_start_space f ∗ writer_slot (ff_writer f))%I.

  Definition fill_post f (Φ : val -> iProp Σ) r :=
    (ff_string f ↦|void*| ∗ fill_header_space f ∗ fill_scratch f ∗ Φ r)%I.

  Definition fill_inputs f h d width n :=
    (pointer_word (ff_string f) h ∗ integer_field (ff_size f) i64 n ∗
      integer_field (ff_kind f) i32 (unit_kind width) ∗ pointer_word (ff_data f) d)%I.

  Lemma wp_fill_frame e api h (Φ : val -> iProp Σ) :
    fntbl_entry api (fill_body e) -∗
    (∀ f, pointer_word (ff_string f) h -∗ fill_header_space f -∗ fill_scratch f -∗
      WPs Goto "#0" {{ fill_blocks e f, fill_post f Φ }}) -∗
    WP call_ptr api h {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|n [|r [|k [|p [|s [|d [|l [|w [|? ?]]]]]]]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]".
      iDestruct "Hlocals" as "(Hn & Hr & Hk & Hp & Hs & Hd & Hl & Hw & _)".
      set f := FillFrame a n r k p s d l w.
      iExists (fill_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[$Ha] [$Hn $Hk $Hd]").
        * done.
        * rewrite /fill_scratch /fill_start_space /writer_slot /f /=. by iFrame.
      + iIntros (v) "(Ha & (Hn & Hk & Hd) & (Hr & (Hp & Hs & Hl) & Hw) & HΦ)".
        rewrite /writer_slot /f /=. by iFrame.
  Qed.
End Frame.
