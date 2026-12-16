From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result VectorCall VariadicCalls ObjectArguments
  StackCall ArgumentStack.
From SnakeEyes.Iris Require Import ArgumentList StackEntry.
From SnakeEyes.CAPI Require Import Reference ObjectCall BuildValue VariadicCalls.

(* On this LP64 target at most [arity - 1] pointers reach the stack.
   The bound covers the signed argument count and multiplication by
   the pointer size even when lookup keeps the receiver. *)
Definition safe_arity (arity : nat) :=
  (8 * Z.of_nat (Nat.pred arity) < 2 ^ 64)%Z.

Section Calls.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive owned : loc -> Id -> iProp Σ.
  Local Notation loans := (borrowed_list (live receive)).

  Definition stack_api kind arity api : iProp Σ :=
    (□ (⌜safe_arity arity⌝ -∗ stack_arguments v mem runtime (live receive) kind arity
      (object_binding owned (with_sentinel api))))%I.

  Lemma local_api m kind arity api :
    vectors m = v -> safe_arity arity ->
    stack_api kind arity api -∗ objects_api m runtime receive owned kind arity api.
  Proof.
    iIntros (Hv Hsafe) "#H".
    iApply (original_spec v mem runtime (live receive) m kind arity _ Hv with "(H [//])").
  Qed.

  Theorem wp_stack kind arity api (args permissions : list (loc * Id)) w :
    safe_arity arity -> length args = arity -> covers permissions args ->
    eligible v kind w args.*2 ->
    stack_api kind arity api -∗ loans permissions -∗ runtime w None -∗
    WP with_sentinel api args.*1 {{ out, loans permissions ∗
      object_post runtime owned (invoke_stack v mem kind args.*2 w) out }}.
  Proof.
    iIntros (Hsafe Hlen Hcover Hok) "#Hapi Hl Hw".
    iPoseProof ("Hapi" with "[//]") as "#H".
    rewrite object_resources_equiv.
    iApply ("H" $! args permissions w with "[] Hl Hw"). by iPureIntro.
  Qed.
End Calls.
