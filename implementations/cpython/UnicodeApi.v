From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs.
Require SnakeEyes.Iris.Codecs.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary CString Reference Ssize ObjectCall Codecs.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeDecode UnicodeSized UnicodeString
  UnicodeInput UnicodeWorker.

Local Open Scope Z_scope.

Section Input.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable ordinary : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation worker := (final_decoder ordinary runtime owned).
  Local Notation post := (object_post runtime owned).
  Local Notation decode := (decode_call ordinary UTF8 None).

  Theorem wp_utf8_decode api stateful :
    fntbl_entry api (impl_PyUnicode_DecodeUTF8 stateful) -∗ worker stateful -∗
    decoder_spec ordinary runtime owned UTF8 api.
  Proof.
    iIntros "#Hfn #Hdecoder !>" (p iv q data errors w Hi) "Hp Hq Hw".
    rewrite -object_resources_equiv. rewrite /decode_expr /=.
    iApply (wp_PyUnicode_DecodeUTF8 _ _ _ _ _ _ _ Hi with "Hfn").
    iApply (wp_wand with "(Hdecoder [//] Hp Hq Hw)"). iIntros (v) "(Hp & Hq & Hpost)".
    by iFrame.
  Qed.

  Lemma wp_utf8_buffer stateful p iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    worker stateful -∗ byte_buffer p data -∗ runtime w None -∗
    WP stateful_call stateful p iv NULL_loc NULL_loc
      {{ v, byte_buffer p data ∗ post (decode data w) v }}.
  Proof.
    iIntros (Hi) "#Hdecoder Hp Hw".
    iPoseProof ("Hdecoder" $! p iv NULL_loc data None w with "[] Hp [] Hw") as "Hrun"; try done.
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & _ & $)".
  Qed.

  (* The sized and terminated constructors only use the decoder on
     their current source, with both optional arguments omitted. *)
  Definition utf8_input stateful p data w :=
    (∀ iv, ⌜val_to_Z iv ssize_t = Some (character_count data)⌝ -∗
      byte_buffer p data -∗ runtime w None -∗
      WP stateful_call stateful p iv NULL_loc NULL_loc
        {{ v, byte_buffer p data ∗ post (decode data w) v }})%I.

  Lemma final_input stateful p data w :
    worker stateful -∗ utf8_input stateful p data w.
  Proof.
    iIntros "Hdecoder". iIntros (iv Hi) "Hp Hw".
    by iApply (wp_utf8_buffer with "Hdecoder Hp Hw").
  Qed.

  Theorem wp_utf8_sized_once e api p iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry api (sized_body e) -∗ utf8_input (us_decode e) p data w -∗
    byte_buffer p data -∗ runtime w None -∗
    WP call_index api p iv {{ v, byte_buffer p data ∗ post (decode data w) v }}.
  Proof.
    iIntros (Hi) "Hfn Hdecoder Hp Hw".
    iApply (wp_PyUnicode_FromStringAndSize e _ _ _ _ _ Hi with "Hfn").
    have Hn : 0 ≤ character_count data by rewrite /character_count; lia.
    rewrite /sized_route decide_False; last lia.
    iDestruct (input_test with "Hp") as "#[%Hnz Htest]".
    iSplitR; first by iApply wp_if_precond_alloc. rewrite decide_True; last done.
    by iApply ("Hdecoder" with "[] Hp Hw").
  Qed.

  Theorem wp_utf8_sized e api :
    fntbl_entry api (sized_body e) -∗ worker (us_decode e) -∗
    sized_input_spec ordinary runtime owned (DecodeText UTF8) api.
  Proof.
    iIntros "#Hfn #Hdecoder !>" (p iv data w Hi) "Hp Hw".
    rewrite -object_resources_equiv /=.
    iApply (wp_utf8_sized_once e _ _ _ _ _ Hi with "Hfn [Hdecoder] Hp Hw").
    by iApply final_input.
  Qed.

  Lemma wp_utf8_terminated_once stateful p iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    utf8_input stateful p data w -∗ cstring p data -∗ runtime w None -∗
    WP stateful_call stateful p iv NULL_loc NULL_loc {{ v, cstring p data ∗ post (decode data w) v }}.
  Proof.
    iIntros (Hi) "Hdecoder Hp Hw".
    iDestruct (terminated_input with "Hp") as "[Hbytes Hclose]".
    iApply (wp_wand with "(Hdecoder [//] Hbytes Hw)"). iIntros (v) "[Hbytes $]".
    by iApply "Hclose".
  Qed.

  Lemma wp_utf8_terminated stateful p iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    worker stateful -∗ cstring p data -∗ runtime w None -∗
    WP stateful_call stateful p iv NULL_loc NULL_loc {{ v, cstring p data ∗ post (decode data w) v }}.
  Proof.
    iIntros (Hi) "Hdecoder Hp Hw".
    iApply (wp_utf8_terminated_once with "[Hdecoder] Hp Hw"); first done.
    by iApply final_input.
  Qed.

  Definition strlen_spec api :=
    (□ ∀ p data, cstring p data -∗
      WP call_ptr api p {{ v, ⌜val_to_Z v u64 = Some (character_count data)⌝ ∗ cstring p data }})%I.

  Definition unicode_overflow e data w :=
    (⌜character_count data > max_int i64⌝ -∗ runtime w None -∗
      WP text_set (str_report e) (str_overflow e) (str_limit e)
        {{ _, post (decode data w) (val_of_loc NULL_loc) }})%I.

  Theorem wp_utf8_string_once e api p data w :
    fntbl_entry api (unicode_string_body e) -∗ strlen_spec (str_length e) -∗
    utf8_input (str_stateful e) p data w -∗ unicode_overflow e data w -∗
    cstring p data -∗ runtime w None -∗
    WP call_ptr api p {{ v, cstring p data ∗ post (decode data w) v }}.
  Proof.
    iIntros "Hfn #Hlen Hdecoder Hoverflow Hp Hw".
    iApply (wp_PyUnicode_FromString with "Hfn").
    iApply (wp_wand with "(Hlen Hp)"). iIntros (v) "[%Hsize Hp]".
    iExists (character_count data). iSplit; first done.
    destruct (decide (character_count data > max_int i64)) as [Hlarge|Hfits].
    - iApply (wp_wand with "(Hoverflow [//] Hw)"). iIntros (r) "Hpost". by iFrame.
    - iIntros (iv Hi). by iApply (wp_utf8_terminated_once with "Hdecoder Hp Hw").
  Qed.

  Theorem wp_utf8_string_input e api p data w :
    fntbl_entry api (unicode_string_body e) -∗ strlen_spec (str_length e) -∗
    worker (str_stateful e) -∗ unicode_overflow e data w -∗
    cstring p data -∗ runtime w None -∗
    WP call_ptr api p {{ v, cstring p data ∗ post (decode data w) v }}.
  Proof.
    iIntros "Hfn Hlen Hdecoder Hoverflow Hp Hw".
    iApply (wp_utf8_string_once with "Hfn Hlen [Hdecoder] Hoverflow Hp Hw").
    by iApply final_input.
  Qed.

  Theorem wp_utf8_string_bounded e api p data w :
    character_count data ≤ max_int i64 ->
    fntbl_entry api (unicode_string_body e) -∗ strlen_spec (str_length e) -∗
    worker (str_stateful e) -∗ cstring p data -∗ runtime w None -∗
    WP call_ptr api p {{ v, cstring p data ∗ post (decode data w) v }}.
  Proof.
    iIntros (Hfits) "Hfn Hlen Hdecoder Hp Hw".
    iApply (wp_utf8_string_input with "Hfn Hlen Hdecoder [] Hp Hw").
    iIntros (Hlarge). lia.
  Qed.

  Theorem wp_utf8_string e api :
    fntbl_entry api (unicode_string_body e) -∗ strlen_spec (str_length e) -∗
    worker (str_stateful e) -∗ (□ ∀ data w, unicode_overflow e data w) -∗
    unsized_spec ordinary runtime owned (DecodeText UTF8) api.
  Proof.
    rewrite /unsized_spec /Iris.Codecs.unsized_spec -object_call_equiv.
    iIntros "#Hfn #Hlen #Hdecoder #Hoverflow !>" (p data w) "Hp Hw".
    iSpecialize ("Hoverflow" $! data w).
    by iApply (wp_utf8_string_input with "Hfn Hlen Hdecoder Hoverflow Hp Hw").
  Qed.
End Input.
