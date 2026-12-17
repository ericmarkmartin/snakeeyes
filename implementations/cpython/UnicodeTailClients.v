From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Text Forward.
From SnakeEyes.CPython Require Import MemCompare UnicodeTailStorage UnicodeTailFrame UnicodeTailApi.
From SnakeEyes.Examples.Text Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.

  (* The direct version can be used on two concrete rows without
     establishing a representation for every reachable world. *)
  Theorem wp_client_tailmatch_storage client api worker e checks links
      p q iv jv dv i j dir s t (R P : iProp Σ) :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z dv i32 = Some dir ->
    fntbl_entry client (impl_client_tailmatch api) -∗
    ut_program api worker e checks -∗ mem_compare (ut_compare e) -∗
    ut_operands e links p q s t R P -∗ R -∗ P -∗
    WP search_expr client (p,q,iv,jv,dv) {{ v,
      ⌜val_to_Z v i64 = Some (search (Tail dir) s t i j)⌝ ∗ R ∗ P }}.
  Proof.
    iIntros (Hi Hj Hd) "Hclient Hapi Hlib Hops HR HP".
    iApply (wp_forward (directed PtrOp) client api
      [val_of_loc p; val_of_loc q; iv; jv; dv] with "Hclient"); try (check_forwarder || check_arguments).
    by iApply (wp_tailmatch_storage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hj Hd
      with "Hapi Hlib Hops HR HP").
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_tailmatch client api worker e checks links :
    fntbl_entry client (impl_client_tailmatch api) -∗
    ut_program api worker e checks -∗ mem_compare (ut_compare e) -∗
    ut_inputs model runtime receiver e links -∗
    search_spec model runtime receiver MatchEnd client.
  Proof.
    iIntros "Hclient Hapi Hlib Hinputs".
    iApply (wp_search _ _ _ MatchEnd _ _ with "Hclient").
    by iApply (wp_tailmatch_api with "Hapi Hlib Hinputs").
  Qed.
End Clients.
