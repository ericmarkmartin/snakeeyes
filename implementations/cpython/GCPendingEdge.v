From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields Finalizers ContextActions ContextCases
  ArgsFinalizer CyclicArguments RescuePass.
From SnakeEyes.Iris Require Import Ownership RescuePass.
From SnakeEyes.CPython Require Import ExceptionFieldsCode ExceptionFieldCell
  ExceptionFieldAssign ReferenceCounts Immortal Decrement Release DropContinuation.

Local Open Scope Z_scope.

(* The only ordinary reference to this payload is the temporary
   obtained when detaching the context. In the four steady states,
   all of its incoming references are fields, including its self-edge. *)
Definition amount i := Z.of_nat
  (multiplicity payload (graph_incoming (graph (world i))) +
   multiplicity payload (Finalizers.roots (world i))).

Lemma counts :
  amount Awaiting = 1 ∧ amount Revived = 2 ∧ amount Detached = 1 ∧ amount Retired = 0.
Proof. by vm_compute. Qed.

Lemma saved_occurrence :
  amount Revived = Z.of_nat
    (multiplicity payload (graph_incoming changed) + multiplicity payload payload_root).
Proof. by vm_compute. Qed.

Section Edge.
  Context `{!refinedcG Σ}.
  Variable ptr : nat -> loc.

  Definition row i : iProp Σ :=
    (exception_cell (ptr src) (Link ContextLink)
       (val_of_loc (if i is Revived then ptr payload else NULL_loc)) ∗
      if i is Retired then emp else full_count (ptr payload) (amount i) 1)%I.

  Lemma test_owner :
    row Revived -∗ wp_if_precond (ptr src) ∗ row Revived.
  Proof.
    iIntros "[[#Hb Hcell] Hword]". iSplitR "Hcell Hword"; last by iFrame.
    iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia.
  Qed.

  Definition clear_entries clear cast xdec dealloc :=
    (fntbl_entry clear (impl_PyException_SetContext xdec cast) ∗
     fntbl_entry cast impl__PyBaseExceptionObject_cast ∗
     xdecref_entries xdec dealloc)%I.

  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat), !ghost_mapG Σ nat bool}.
  Variable γ : object_names.
  Variable η κ : gname.

  (* The store publishes the shorter graph. The displaced field
     occurrence remains live for the decrement. It cannot be the
     final owner, so the deallocator needs no specification. *)
  Theorem wp_clear_edge clear cast xdec dealloc :
    clear_entries clear cast xdec dealloc -∗
    stage γ η κ Revived -∗ row Revived -∗
    WP Call (Val clear) [Val (ptr src); Val NULL_loc] {{ _,
      stage γ η κ Detached ∗ row Detached }}.
  Proof.
    iIntros "(Hclear & Hcast & Hdrop) Hs [Hcell Hcount]".
    iApply (wp_exception_assignment None clear cast xdec (ptr src) _
      with "Hclear Hcast"); first by exists NULL_loc; apply val_to_of_loc.
    iExists (val_of_loc (ptr payload)). iFrame "Hcell". iIntros "Hcell".
    iMod (detach_context with "Hs") as "[Hs Hx]".
    iApply (wp_xdec_nonnull with "Hdrop").
    destruct counts as (_ & Htwo & Hone & _).
    iExists 2,1%Qp. iSplit; first by iPureIntro; split; first split.
    iEval (rewrite Htwo) in "Hcount". iFrame "Hcount".
    iIntros "Hcount". iMod (dispose_context with "Hs Hx") as "Hs".
    iModIntro. iFrame "Hs". rewrite /row Hone. by iFrame.
  Qed.
End Edge.
