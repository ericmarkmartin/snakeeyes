From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Ssize CString Binding Text.
Require SnakeEyes.Iris.StoredText.

Section StoredText.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition stored_bytes_spec mode kind api :=
    Iris.StoredText.stored_bytes_spec model runtime receiver cstring mode
      (match kind with CompareASCII => true | EqualUTF8 => false end)
      (caesium_binding (pair_expr api) integer_value).

  Definition stored_sized_spec mode api :=
    Iris.StoredText.stored_sized_spec model runtime receiver index_value byte_buffer mode
      (caesium_binding (sized_expr api) integer_value).

  Lemma stored_bytes_canonical kind api :
    stored_bytes_spec (canonical_mode model) kind api ⊣⊢
    bytes_spec model runtime receiver kind api.
  Proof.
    exact (Iris.StoredText.stored_bytes_canonical model runtime receiver cstring
      (match kind with CompareASCII => true | EqualUTF8 => false end)
      (caesium_binding (pair_expr api) integer_value)).
  Qed.

  Lemma stored_sized_canonical api :
    stored_sized_spec (canonical_mode model) api ⊣⊢
    sized_spec model runtime receiver api.
  Proof.
    exact (Iris.StoredText.stored_sized_canonical model runtime receiver index_value byte_buffer
      (caesium_binding (sized_expr api) integer_value)).
  Qed.
End StoredText.
