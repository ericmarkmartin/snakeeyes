From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects RootDrain ContextActions ContextCases ArgsFinalizer
  ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.CAPI Require Import Unary HandleTable.
From SnakeEyes.CPython Require Import DropContinuation ExactRoots ExactLast TupleDropQueue ArgumentDropPlan.

Section Items.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation current := (exact_state (W:=frame nat) γ η argument_outside argument_fixed ptr).
  Local Notation dying := (exact_dying (W:=frame nat) argument_outside argument_fixed γ η ptr).

  Definition payload_dying order :=
    dying active published (ledger order) None payload.

  (* In [payload;payload] the high index drops first. The destructor
     sees the same active heap and ledger as in the one-slot case. *)
  Theorem wp_argument_items xdec dealloc twice order (P : iProp Σ) :
    xdecref_entries xdec dealloc -∗ list_roots γ (rev (items twice)) -∗
    current (<[old := None]> (installed twice)) published
      (pinned (ledger order) (rev (items twice))) None -∗
    (payload_dying order -∗ WP call_ptr dealloc (ptr payload) {{ _, P }}) -∗
    drop_queue ptr xdec (rev (items twice)) P.
  Proof.
    rewrite empty_slot.
    iIntros "Hdec Hroots Hw Hnext".
    iApply (wp_queue_handoff ptr γ η argument_outside argument_fixed xdec dealloc active published
      (ledger order) None (rev (items twice)) (first_drops twice) payload [] P
      (argument_queue twice order) (argument_bound twice order) eq_refl eq_refl
      with "Hdec Hroots Hw").
    rewrite pin_empty. iIntros "Hdying _". by iApply ("Hnext" with "Hdying").
  Qed.
End Items.
