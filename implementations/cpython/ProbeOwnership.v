From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Lookup HookOverride.
From SnakeEyes.Iris Require Import Ownership RootList Tracing HookOverride.
From SnakeEyes.Palladium Require Import ExpressionEffects ExpressionTransition ExpressionHookOwnership
  StackCallbackGraph.

Local Open Scope nat_scope.

(* Caller and arguments, a retained descriptor, and the code objects
   with their constant and name entries. The separate operand roots
   are released after reentry. The alias of 6 returned on success
   must survive release of the name operand. *)
Definition probe_pins := [13;10;11;4;14;12;2;6].
Definition probe_operands := [10;11;11;2;6].

Lemma pin_liveness : Forall (live (field_heap hook_start)) probe_pins.
Proof.
  repeat constructor; first [by exists hook_object|by exists old_hook|by exists hook_subject].
Qed.

Lemma operand_liveness : Forall (live (field_heap hook_start)) probe_operands.
Proof. repeat constructor; first [by exists hook_object|by exists hook_subject]. Qed.

Section Ownership.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  Definition probe_ledger w (xs : list nat) : iProp Σ :=
    (tracing_state γ (field_heap w) (list_to_set_disj xs) ∗ list_roots γ xs)%I.

  Lemma lend_operands :
    probe_ledger hook_start probe_pins ==∗
    probe_ledger hook_start (probe_pins ++ probe_operands).
  Proof.
    iIntros "[[Hs Hfacts] Hroots]".
    iMod (acquire_list_roots _ _ _ _ operand_liveness with "Hs") as "[Hs Hops]".
    rewrite /probe_ledger list_to_set_disj_app list_roots_app. by iFrame.
  Qed.

  Lemma collect_reader model answer final :
    reader_update (Σ:=Σ) model answer final ->
    probe_ledger hook_start (probe_pins ++ probe_operands) ==∗
    probe_ledger final (exit_identity (name_exception (λ _ : unit,7) answer) :: probe_pins).
  Proof.
    iIntros (Hupdate) "[Hs Hroots]".
    iMod (proj2 Hupdate γ _ with "Hs") as "([Hs Hfacts] & Hr)".
    iEval (rewrite list_roots_app) in "Hroots". iDestruct "Hroots" as "[Hpins Hops]".
    iMod (release_list_roots with "Hs Hops") as "Hs".
    have He : exit_identity (name_exception (λ _ : unit,7) answer) = field_identity answer
      by destruct answer.
    rewrite He /probe_ledger list_roots_cons list_to_set_disj_cons. iFrame.
    iEval (rewrite list_to_set_disj_app) in "Hs".
    replace ({[+ field_identity answer +]} ⊎ (list_to_set_disj probe_pins : gmultiset nat))
      with ((list_to_set_disj probe_pins ⊎ list_to_set_disj probe_operands ⊎
        {[+ field_identity answer +]}) ∖ list_to_set_disj probe_operands : gmultiset nat).
    2: { apply gmultiset_eq. intros z. rewrite multiplicity_difference !multiplicity_disj_union. lia. }
    done.
  Qed.

  Lemma probe_live w xs :
    probe_ledger w xs -∗ ⌜heap_closed (field_heap w) ∧ Forall (live (field_heap w)) xs⌝.
  Proof.
    iIntros "[[Hs _] Hr]". iSplit.
    - by iApply (store_closed with "Hs").
    - by iApply (list_roots_live with "Hs Hr").
  Qed.
End Ownership.
