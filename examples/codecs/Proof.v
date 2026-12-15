From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ternary Forward CString Codecs.
From SnakeEyes.Examples.Codecs Require Import Code.
Local Open Scope string_scope.

Inductive encoder := EAscii | ELatin | E8 | E16 | E32 | EEscape | ERaw | EFile.
Definition encoder_client op :=
  match op with
  | EAscii => (ASCII, impl_client_encode_ascii) | ELatin => (Latin1, impl_client_encode_latin)
  | E8 => (UTF8, impl_client_encode_utf8) | E16 => (UTF16, impl_client_encode_utf16)
  | E32 => (UTF32, impl_client_encode_utf32) | EEscape => (Escape, impl_client_encode_escape)
  | ERaw => (RawEscape, impl_client_encode_raw) | EFile => (Filesystem, impl_client_encode_fs)
  end.

Inductive decoder := DAscii | DLatin | D7 | D8 | DEscape | DRaw | DLocale.
Definition decoder_client op :=
  match op with
  | DAscii => (ASCII, impl_client_decode_ascii) | DLatin => (Latin1, impl_client_decode_latin)
  | D7 => (UTF7, impl_client_decode_utf7) | D8 => (UTF8, impl_client_decode_utf8)
  | DEscape => (Escape, impl_client_decode_escape) | DRaw => (RawEscape, impl_client_decode_raw)
  | DLocale => (Locale, impl_client_decode_locale_size)
  end.

Inductive sized := AsBytes | AsArray | AsUnicode | AsFile.
Definition sized_client op :=
  match op with
  | AsBytes => (CopyBytes Bytes, impl_client_sized_bytes)
  | AsArray => (CopyBytes ByteArray, impl_client_sized_array)
  | AsUnicode => (DecodeText UTF8, impl_client_sized_unicode)
  | AsFile => (DecodeText Filesystem, impl_client_sized_fs)
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_encoder op client api :
    let '(scheme, fn) := encoder_client op in
    fntbl_entry client (fn api) -∗ encoder_spec model runtime receiver owned_ref scheme api -∗
    encoder_spec model runtime receiver owned_ref scheme client.
  Proof.
    destruct op; iIntros "#Hfn #Hapi !>" (p x s w) "Hp Hw";
      iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_decoder op client api :
    let '(scheme, fn) := decoder_client op in
    fntbl_entry client (fn api) -∗ decoder_spec model runtime owned_ref scheme api -∗
    decoder_spec model runtime owned_ref scheme client.
  Proof.
    destruct op; iIntros "#Hfn #Hapi !>" (p i q bytes errors w Hi) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p i q bytes errors w with "[] Hp Hq Hw") as "Hcall"; try done;
      iApply (wp_forward_three client api (IntOp ssize_t) with "Hfn Hcall");
      (exact (val_to_Z_length _ _ _ Hi) || exact (mem_cast_id_int _ _ _ Hi)).
  Qed.

  Lemma wp_sized op client api :
    let '(kind, fn) := sized_client op in
    fntbl_entry client (fn api) -∗ sized_input_spec model runtime owned_ref kind api -∗
    sized_input_spec model runtime owned_ref kind client.
  Proof.
    destruct op; iIntros "#Hfn #Hapi !>" (p i bytes w Hi) "Hp Hw";
      iApply (wp_forward_index _ _ _ _ (Z.of_nat (length bytes)) with "Hfn"); try done;
      iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_unsized (fs : bool) client api :
    let kind := if fs then DecodeText Filesystem else CopyBytes Bytes in
    fntbl_entry client ((if fs then impl_client_fs else impl_client_bytes) api) -∗
    unsized_spec model runtime owned_ref kind api -∗ unsized_spec model runtime owned_ref kind client.
  Proof.
    destruct fs; iIntros (kind) "#Hfn #Hapi !>"; iIntros (p bytes w) "Hp Hw";
      iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_encode_locale client api :
    fntbl_entry client (impl_client_encode_locale api) -∗
    locale_encoder_spec model runtime receiver owned_ref api -∗ locale_encoder_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x s errors w) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_decode_locale client api :
    fntbl_entry client (impl_client_decode_locale api) -∗
    locale_decoder_spec model runtime owned_ref api -∗ locale_decoder_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q bytes errors w) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_encode client api :
    fntbl_entry client (impl_client_encode api) -∗
    named_encoder_spec model runtime receiver owned_ref api -∗ named_encoder_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r x s encoding errors w) "Hp Hq Hr Hw".
    iApply (wp_forward_three client api PtrOp with "Hfn"); [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply ("Hapi" with "Hp Hq Hr Hw").
  Qed.

  Lemma wp_decode client api :
    fntbl_entry client (impl_client_decode api) -∗
    named_decoder_spec model runtime owned_ref api -∗ named_decoder_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i q r bytes encoding errors w Hi) "Hp Hq Hr Hw".
    iApply (wp_forward [("buf", PtrOp); ("size", IntOp ssize_t); ("encoding", PtrOp); ("errors", PtrOp)]
      client api [val_of_loc p; i; val_of_loc q; val_of_loc r] with "Hfn");
      [check_forwarder | check_arguments |].
    iApply ("Hapi" with "[] Hp Hq Hr Hw"). done.
  Qed.

  Corollary wp_decode_utf8_invalid client api p i q data errors w :
    val_to_Z i ssize_t = Some (character_count data) -> ~ decodable UTF8 data ->
    strict_handler model w UTF8 errors ->
    fntbl_entry client (impl_client_decode_utf8 api) -∗ decoder_spec model runtime owned_ref UTF8 api -∗
    byte_buffer p data -∗ optional_cstring q errors -∗ runtime w None -∗
    WP call_three client p i q {{ v, byte_buffer p data ∗ optional_cstring q errors ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e after,
        ⌜decode_call model UTF8 errors data w (Raised e) after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hbad Hstrict) "Hfn Hapi Hp Hq Hw".
    iApply (wp_invalid_utf8 model runtime owned_ref client p i q data errors w Hi Hbad Hstrict
      with "[Hfn Hapi] Hp Hq Hw"). by iApply (wp_decoder D8 with "Hfn Hapi").
  Qed.
End Clients.
