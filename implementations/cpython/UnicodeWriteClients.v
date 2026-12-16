From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed StringMutation.
From SnakeEyes.CAPI Require Import Unary Forward StringMutation.
From SnakeEyes.CPython Require Import IndexBounds UnicodeClass UnicodeMaximum UnicodeModifiable
  UnicodeWriteFrame UnicodeWrite UnicodeWriteApi UnicodeMutable.
From SnakeEyes.Examples.StringMutation Require Import Code.
Require SnakeEyes.Examples.StringMutation.Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.

  Theorem wp_client_write_mutable e m links client api p iv cv i ch c flags data :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    in_range i (Z.of_nat (length data)) = true -> ch ≤ class_limit c ->
    fntbl_entry client (impl_client_write api) -∗ write_entries e m links api c -∗
    mutable_text p (mo_base m) c flags data -∗
    WP unicode_write client p iv cv {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      mutable_text p (mo_base m) c flags (replace_at data i (Some ch)) }}.
  Proof.
    iIntros (Hi Hch Hin Hwidth) "Hfn Hentries Htext".
    iApply (wp_forward [("receiver", PtrOp); ("index", IntOp ssize_t); ("ch", IntOp u32)]
      client api [val_of_loc p; iv; cv] with "Hfn"); [check_forwarder|check_arguments|].
    by iApply (wp_write_mutable _ _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hin Hwidth with "Hentries Htext").
  Qed.

  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.
  Let handle := storage_ref owned_ref building Characters.

  Theorem wp_client_write_api e m links client api :
    fntbl_entry client (impl_client_write api) -∗ write_entries e m links api CompactASCII -∗
    write_rows model runtime handle m -∗ write_reports model runtime handle e -∗
    write_api model runtime owned_ref building client.
  Proof.
    iIntros "Hclient Hentries Hrows Hreports".
    iApply (Examples.StringMutation.Proof.wp_write with "Hclient").
    by iApply (wp_write_char_api with "Hentries Hrows Hreports").
  Qed.
End Clients.
