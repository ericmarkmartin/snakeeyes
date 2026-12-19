From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text Codecs StoredText StringMutation.
From SnakeEyes.CAPI Require Import CString Text StoredText StringMutation.
From SnakeEyes.Examples.WriteEqual Require Import Code Body Api.

Section Write.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable mode : W -> O -> text_storage.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.

  (* On an initialized object a successful replacement always leaves
     a complete string, even if its physical storage is now wider. *)
  Theorem wp_client_write_equal client equal store p iv cv q nv x s i ch bytes w :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    val_to_Z nv i64 = Some (character_count bytes) ->
    storage_view model Characters w x (map Some s) ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_api model runtime owned building store -∗
    stored_sized_spec (strings (codecs model)) runtime owned mode equal -∗
    owned p x -∗ byte_buffer q bytes -∗ runtime w None -∗
    WP write_equal client p iv cv q nv
      {{ write_equal_result model mode runtime owned building p q x (map Some s) i ch bytes w }}.
  Proof.
    iIntros (Hi Hch Hn Hview) "Hfn Hwrite Hequal Hp Hq Hw".
    iApply (wp_write_equal_api _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hn Hview
      (replace_initialized s i ch) with "Hfn Hwrite Hequal [Hp] Hq Hw").
    by rewrite initialized.
  Qed.
End Write.
