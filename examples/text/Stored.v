From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text StoredText.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Forward Slices Text StoredText.
From SnakeEyes.Examples.Text Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable mode : W -> O -> text_storage.

  Lemma wp_stored_bytes kind client api :
    fntbl_entry client (match kind with CompareASCII => impl_client_compare_ascii api
                                      | EqualUTF8 => impl_client_equal_utf8 api end) -∗
    stored_bytes_spec model runtime receiver mode kind api -∗
    stored_bytes_spec model runtime receiver mode kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x s bytes w Hbytes) "Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_stored_size client api :
    fntbl_entry client (impl_client_equal_size api) -∗
    stored_sized_spec model runtime receiver mode api -∗
    stored_sized_spec model runtime receiver mode client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i x s bytes w Hi) "Hp Hq Hw".
    iApply (wp_forward [("obj", PtrOp); ("str", PtrOp); ("size", IntOp ssize_t)]
      client api [val_of_loc p; val_of_loc q; i] with "Hfn"); [check_forwarder | check_arguments |].
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.
End Clients.
