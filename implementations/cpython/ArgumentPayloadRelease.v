From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects RootDrain QuietPrefix ContextActions ContextCases
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership Collection RootList RegisteredHeap.
Require SnakeEyes.Iris.ArgsFinalizer.
From SnakeEyes.CAPI Require Import Unary HandleTable.
From SnakeEyes.CPython Require Import Immortal ReleaseCode ReferenceWrappers DropContinuation
  ExactRoots ExactLast ExactMembers TupleDropBound TupleDropQueue ArgumentDropPlan
  ArgumentExactFields ArgumentPayload ArgumentPayloadAccess ArgumentPayloadDealloc.

Section Export.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.

  (* The body's explicit Py_DecRef calls use the same slot queue as
     the tuple loop, via a public wrapper for each element. *)
  Lemma export_queue api xdec xs P :
    fntbl_entry api (impl_Py_DecRef xdec) -∗
    drop_queue ptr xdec xs P -∗ drop_queue ptr api xs P.
  Proof.
    induction xs as [|x xs IH]; first by iIntros "_ $".
    rewrite !queue_cons. iIntros "#Hapi Hqueue".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hapi").
    iApply (wp_wand with "Hqueue"). iIntros (_) "Hqueue". by iApply (IH with "Hapi Hqueue").
  Qed.
End Export.

Definition payload_members := [src;target;spare].

Lemma payload_bound order :
  below_immortal argument_outside argument_fixed removed (ledger order) payload_members.
Proof.
  intros x Hx _. rewrite /payload_members !elem_of_cons elem_of_nil in Hx.
  destruct Hx as [->|[->|[->|[]]]]; by destruct order; vm_compute.
Qed.

Lemma payload_quiet order : quiet removed (ledger order) payload_members.
Proof. apply first_none. by destruct order; vm_compute. Qed.

Section Release.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation current := (exact_state (W:=frame nat) γ η argument_outside argument_fixed ptr).
  Local Notation own := (payload_words (ptr payload) (ptr src) (ptr target) (ptr spare)).

  Definition returned_payload order :=
    exact_dying (W:=frame nat) argument_outside argument_fixed γ η ptr final disposed
      (ledger order) None payload.

  (* Account for the returned temporary occurrence, retire the record,
     then hand off the three detached references in execution order. *)
  Lemma detach_payload order :
    returned_payload order ==∗ retired γ payload ∗ full_count (ptr payload) 0 1 ∗
      list_roots γ payload_members ∗
      current removed result (pinned (ledger order) payload_members) None.
  Proof.
    iIntros "(Hw & Hx & Hothers & $)".
    iMod (Iris.ArgsFinalizer.finish_at (ledger order) γ η site with "Hw Hx") as "Hw".
    iMod (retire_members γ η argument_outside argument_fixed ptr final result (ledger order)
      None payload closure payload_members ArgumentDisposal.dying eq_refl eq_refl (no_escape order)
      with "Hw Hothers") as "($ & $ & Hw)".
    by iEval (rewrite exact_heap) in "Hw".
  Qed.

  Theorem payload_release api xdec dealloc free order (Q : iProp Σ) :
    fntbl_entry api (impl_Py_DecRef xdec) -∗ xdecref_entries xdec dealloc -∗
    returned_payload order -∗ argument_cell tab disposed -∗ own -∗
    (full_count (ptr payload) 0 1 -∗ own -∗ WP call_ptr free (ptr payload) {{ _, Q }}) ==∗
    payload_cleanup api free (ptr payload) (payload_finished γ η tab order ∗ Q).
  Proof.
    iIntros "Hapi Hdec Hw Harg Hwords Hfree".
    iMod (detach_payload with "Hw") as "(Hdead & Hzero & Hroots & Hw)".
    iModIntro. iExists (ptr src), (ptr target), (ptr spare). iFrame "Hwords".
    set R := (payload_finished γ η tab order ∗ Q)%I.
    set K := (own -∗ WP call_ptr free (ptr payload) {{ _, R }})%I.
    iAssert (drop_queue ptr api payload_members K) with "[-]" as "Hqueue".
    - iApply (export_queue with "Hapi").
      iApply (wp_quiet_queue ptr γ η argument_outside argument_fixed xdec dealloc
        removed result (ledger order) None payload_members K
        (payload_bound order) (payload_quiet order) with "Hdec Hroots Hw").
      iIntros "Hw Hwords".
      iApply (wp_wand with "(Hfree Hzero Hwords)"). iIntros (_) "HQ".
      rewrite /R /payload_finished. by iFrame.
    - by iEval (rewrite /payload_members !queue_cons) in "Hqueue".
  Qed.
End Release.
