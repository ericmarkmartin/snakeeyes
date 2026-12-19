From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextActions ContextCases ExceptionFields
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership Collection.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable.
Require SnakeEyes.CAPI.ExceptionSlot.
From SnakeEyes.CPython Require Import TuplePushFrame TupleFreeFrame TupleDropDispatch
  ExceptionFieldPromote ExceptionArgsWrite ArgumentDropPlan ArgumentExactFields ArgumentPayload
  ArgumentRelease.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof Counted Disposed.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable e : tuple_drop.
  Variable push : tuple_push.
  Variable t interp : loc.
  Variable b : Z.
  Variable succ pred : loc.
  Variable twice : bool.
  Variable P : Z -> loc -> iProp Σ.
  Local Notation ptr := (address tab).
  Local Notation ref x := (ExceptionSlot.owned γ tab (λ _,emp%I) (ptr x) x).

  Definition argument_run :=
    argument_machine tab (argument_tuple tab e push t interp b succ pred twice)
      (argument_recycled tab push t interp b twice P).

  (* The early read keeps the first replacement alive. A late read
     observes the second replacement made during payload destruction. *)
  Theorem wp_argument_swap order client get set drop code cast inc dealloc :
    push_base push = ptr 0%nat -> 50 < b ->
    fntbl_entry client (implementation order get set drop) -∗
    exception_reads Args get code -∗
    args_writes set cast inc (td_xdec e) dealloc -∗
    tuple_release_entries e push drop dealloc -∗
    payload_destructor γ η tab e push t interp b succ pred (argument_length twice) order P -∗
    ref src -∗ ref target -∗ Counted.state γ η argument_run (initial twice) -∗
    WP call_pair client (ptr src) (ptr target) {{ v, ref src ∗ ref target ∗
      Counted.output γ tab (λ _,emp%I) (answer order) v ∗ retired γ old ∗ retired γ payload ∗
      Counted.state γ η argument_run (issued_live order) }}.
  Proof.
    iIntros (Hbase Hb) "Hclient #Hget Hset Hdrop Hcallback Hr Ht Hw".
    iApply (wp_disposed γ η tab argument_run (λ _,emp%I) order twice
      with "Hclient [] [Hset] [] [Hdrop Hcallback] Hr Ht Hw").
    - by iApply (read_argument _ _ _ _ _ _ _ _ (old_accessible twice) with "Hget").
    - by iApply (write_argument with "Hset").
    - by iApply (read_argument _ _ _ _ _ _ _ _ (answer_accessible twice order) with "Hget").
    - by iApply (wp_argument_release _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbase Hb with "Hdrop Hcallback").
  Qed.
End Clients.
