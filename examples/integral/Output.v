From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result IndexedInteger OverflowCell.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Binary Integral OutputCell OverflowCell.
From SnakeEyes.Examples.Integral Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable access : cell_access W O E.
  Variable wide : bool.
  Local Notation body :=
    (if wide then impl_client_ll_overflow else impl_client_long_overflow).
  Local Notation at_cell := (monitored_at m runtime receiver access).

  Theorem wp_monitored_client client api p slot x w :
    fntbl_entry client (body api) -∗ at_cell api p slot x w -∗
    receiver p x -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
    WP call_pair client p slot {{ monitored_post m runtime receiver access p slot x w }}.
  Proof.
    iIntros "Hfn Hcall Hp Hs Hw". iPoseProof ("Hcall" with "Hp Hs Hw") as "H".
    destruct wide; by iApply (wp_forward_pair with "Hfn H").
  Qed.

  Theorem wp_monitored_exact client api p slot x w out flag after :
    (forall r z last, convert m access x w r z last -> r = out /\ z = flag /\ last = after) ->
    fntbl_entry client (body api) -∗ at_cell api p slot x w -∗
    receiver p x -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
    WP call_pair client p slot {{ v, ⌜val_to_Z v i64 = Some (overflow_pair out).1⌝ ∗
      receiver p x ∗ stored_int i32 slot flag ∗ runtime after (pending_error out) }}.
  Proof.
    iIntros (Hknown) "Hfn Hcall Hp Hs Hw".
    iPoseProof (wp_monitored_known m runtime receiver access api p slot x w out flag after
      Hknown with "Hcall Hp Hs Hw") as "H".
    destruct wide; by iApply (wp_forward_pair with "Hfn H").
  Qed.

  Corollary wp_safe_client client api p slot x w :
    safe_output m access x w ->
    fntbl_entry client (body api) -∗ at_cell api p slot x w -∗
    receiver p x -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
    WP call_pair client p slot {{ overflow_post (indexed_model m) runtime receiver p slot x w }}.
  Proof.
    iIntros (Hsafe) "Hfn Hcall Hp Hs Hw".
    iPoseProof (wp_safe_output m runtime receiver access api p slot x w Hsafe
      with "Hcall Hp Hs Hw") as "H".
    destruct wide; by iApply (wp_forward_pair with "Hfn H").
  Qed.
End Clients.
