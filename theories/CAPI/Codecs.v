From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ternary CString Reference.

Section Codecs.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition encoder_spec scheme (api : loc) : iProp Σ :=
    (□ ∀ p x s w, ⌜string_view (strings model) w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗ object_post runtime owned_ref (encode model scheme None x s w) v }})%I.

  Definition named_encoder_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r x s encoding errors w, ⌜string_view (strings model) w x s⌝ -∗
      receiver p x -∗ optional_cstring q encoding -∗ optional_cstring r errors -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) r {{ v, receiver p x ∗ optional_cstring q encoding ∗
        optional_cstring r errors ∗ object_post runtime owned_ref (encode model (Named encoding) errors x s w) v }})%I.

  Definition locale_encoder_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x s errors w, ⌜string_view (strings model) w x s⌝ -∗
      receiver p x -∗ optional_cstring q errors -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ optional_cstring q errors ∗
        object_post runtime owned_ref (encode model Locale errors x s w) v }})%I.

  Definition unsized_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p bytes w, cstring p bytes -∗ runtime w None -∗
      WP call_ptr api p {{ v, cstring p bytes ∗ object_post runtime owned_ref (input_call model kind bytes w) v }})%I.

  (* Non-null, initialized byte input. The NULL cases for bytes and
     bytearray require an uninitialized output buffer contract. *)
  Definition sized_input_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p i bytes w, ⌜val_to_Z i ssize_t = Some (Z.of_nat (length bytes))⌝ -∗
      byte_buffer p bytes -∗ runtime w None -∗ WP call_index api p i
        {{ v, byte_buffer p bytes ∗ object_post runtime owned_ref (input_call model kind bytes w) v }})%I.

  (* DecodeLocaleAndSize also requires a trailing NUL, unlike UTF-8. *)
  Definition source scheme : loc -> list Z -> iProp Σ := match scheme with Locale => cstring | _ => byte_buffer end.
  Definition decoder_spec scheme (api : loc) : iProp Σ :=
    (□ ∀ p i q bytes errors w, ⌜val_to_Z i ssize_t = Some (Z.of_nat (length bytes))⌝ -∗
      source scheme p bytes -∗ optional_cstring q errors -∗ runtime w None -∗
      WP call_three api p i q {{ v, source scheme p bytes ∗ optional_cstring q errors ∗
        object_post runtime owned_ref (decode_call model scheme errors bytes w) v }})%I.

  Definition locale_decoder_spec (api : loc) : iProp Σ :=
    (□ ∀ p q bytes errors w, cstring p bytes -∗ optional_cstring q errors -∗ runtime w None -∗
      WP call_pair api p q {{ v, cstring p bytes ∗ optional_cstring q errors ∗
        object_post runtime owned_ref (decode_call model Locale errors bytes w) v }})%I.

  Definition named_decoder_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q r bytes encoding errors w, ⌜val_to_Z i ssize_t = Some (Z.of_nat (length bytes))⌝ -∗
      byte_buffer p bytes -∗ optional_cstring q encoding -∗ optional_cstring r errors -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val i; Val q; Val r] {{ v, byte_buffer p bytes ∗
        optional_cstring q encoding ∗ optional_cstring r errors ∗
        object_post runtime owned_ref (decode_call model (Named encoding) errors bytes w) v }})%I.
End Codecs.
