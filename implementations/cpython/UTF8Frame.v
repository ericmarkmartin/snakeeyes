From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import UnicodeWorkerCode UnicodeDecode.

Local Open Scope string_scope.

(* Keep the entire writer and error-handler tail in the translated CFG.
   The fast-path proof calls only the first five services. *)
Record utf8_env := UTF8Env {
  uw_empty : loc; uw_char : loc; uw_new : loc; uw_data : loc; uw_ascii : loc;
  uw_blank : loc; uw_continuation : loc; uw_encoding : loc; uw_end : loc; uw_start : loc;
  uw_is_ascii : loc; uw_write : loc; uw_drop : loc; uw_dealloc : loc; uw_finish : loc;
  uw_init : loc; uw_prepare : loc; uw_inline : loc; uw_handler : loc;
  uw_ascii_lib : loc; uw_ucs1_lib : loc; uw_ucs2_lib : loc; uw_ucs4_lib : loc;
  uw_error : loc
}.

Definition utf8_body e :=
  impl_unicode_decode_utf8 (uw_blank e) (uw_continuation e) (uw_encoding e)
    (uw_end e) (uw_start e) (uw_data e) (uw_is_ascii e) (uw_new e) (uw_write e)
    (uw_drop e) (uw_dealloc e) (uw_finish e) (uw_init e) (uw_prepare e)
    (uw_inline e) (uw_handler e) (uw_ascii e) (uw_ascii_lib e) (uw_char e)
    (uw_ucs1_lib e) (uw_ucs2_lib e) (uw_ucs4_lib e) (uw_error e) (uw_empty e).

Record utf8_frame := UTF8Frame {
  uf_s : loc; uf_n : loc; uf_handler : loc; uf_errors : loc; uf_consumed : loc;
  uf_last : loc; uf_i : loc; uf_ch : loc; uf_end : loc; uf_msg : loc;
  uf_kind : loc; uf_first : loc; uf_u : loc; uf_obj : loc; uf_starts : loc;
  uf_writer : loc; uf_exc : loc
}.

Definition utf8_blocks e f :=
  let fn := utf8_body e in
  let slots := [uf_s f; uf_n f; uf_handler f; uf_errors f; uf_consumed f;
    uf_last f; uf_i f; uf_ch f; uf_end f; uf_msg f; uf_kind f; uf_first f;
    uf_u f; uf_obj f; uf_starts f; uf_writer f; uf_exc f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Definition uf_layout f :=
  has_layout_loc (uf_s f) void* ∧ has_layout_loc (uf_n f) (it_layout i64) ∧
  has_layout_loc (uf_consumed f) void*.

Ltac utf8_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition uf_inputs f p iv consumed :=
    (uf_s f ↦ val_of_loc p ∗ uf_n f ↦ iv ∗ uf_consumed f ↦ val_of_loc consumed)%I.

  Definition uf_locals f :=
    (uf_end f ↦|void*| ∗ uf_u f ↦|void*| ∗ uf_starts f ↦|void*|)%I.

  Definition uf_post f (Φ : val -> iProp Σ) v :=
    (uf_s f ↦|void*| ∗ uf_n f ↦|it_layout i64| ∗ uf_consumed f ↦|void*| ∗
      uf_locals f ∗ Φ v)%I.

  Lemma wp_utf8_frame e api p iv n errors consumed Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (utf8_body e) -∗
    (∀ f, ⌜uf_layout f⌝ -∗ uf_inputs f p iv consumed -∗ uf_locals f -∗
      WPs Goto "#0" {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WP utf8_core api p iv errors consumed {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv; i2v 0 u32; val_of_loc errors;
      val_of_loc consumed] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; first done.
      do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|s ? rest ? Hs Hrest]; subst.
      inversion Hrest as [|nslot ? tail ? Hn Htail]; subst.
      inversion Htail as [|h ? more ? Hh Hmore]; subst.
      inversion Hmore as [|err ? other ? Herr Hother]; subst.
      inversion Hother as [|out ? left ? Hout Hleft]; subst. inversion Hleft; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|last [|i [|ch [|stop [|msg [|kind [|start [|u
        [|obj [|base [|writer [|exc [|? ?]]]]]]]]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Hs & Hn & Hh & Herr & Hout & _)".
      iDestruct "Hlocals" as "(Hlast & Hi & Hch & Hend & Hmsg & Hkind & Hfirst &
        Hu & Hobj & Hbase & Hwriter & Hexc & _)".
      set f := UTF8Frame s nslot h err out last i ch stop msg kind start u obj base writer exc.
      iExists (uf_post f Φ). iSplitL "Hbody Hs Hn Hout Hend Hu Hbase".
      + iApply ("Hbody" $! f with "[] [$Hs $Hn $Hout] [$Hend $Hu $Hbase]").
        iPureIntro. by repeat split.
      + iIntros (v) "(Hs & Hn & Hout & (Hend & Hu & Hbase) & HΦ)".
        iPoseProof (forget_int _ u32 (i2v 0 u32) 0 Hh ltac:(done) with "Hh") as "Hh".
        iPoseProof (forget_pointer _ _ Herr with "Herr") as "Herr".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
