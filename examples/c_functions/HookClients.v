From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language StackWP DescriptorContract UseResult
  GetterHeap HookStackGraph HookStackContract HookClient.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge HookCallbacks.

Local Open Scope nat_scope.

(* The public client has no premise about native space, addresses or
   increment history. The binding packages these with its runtime.
   The input state must be owned even on a path that skips Echo. *)
Section Queries.
  Context {Aux : Type}.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable retain : nat -> hook_state * Aux -> hook_state * Aux.
  Hypothesis Hkeep : ∀ x w, (retain x w).1 = w.1.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state (hook_memory Aux) nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation entry accept := (stack_call (compiled_hooks accept ptr syms retain) δ).
  Local Notation runtime := (hook_runtime (Aux:=Aux) syms γ δ).
  Local Notation hold := (root γ).
  Local Notation installed := (registered_state runtime hold 22).
  Local Notation client a := (use_result (registered_pair 22 (entry a))).

  Lemma compiled_read_again :
    hold 2 -∗ hold 6 -∗ installed (Installed true,0) None -∗
    run (client true) (2,6) (λ p, ⌜p = (Some 6,Returned 13)⌝ ∗ hold 2 ∗ hold 6 ∗
      hold 6 ∗ hold 13 ∗ installed (Replaced,1) None).
  Proof.
    iApply (recover_and_read runtime hold 22 (entry true)).
    iApply (public_hook_query true ptr syms retain Hkeep γ δ 22 (or_intror eq_refl)).
  Qed.

  Lemma compiled_reread_missing accept b :
    hold 2 -∗ hold 12 -∗ installed (Installed b,0) None -∗
    run (client accept) (2,12) (λ p, ⌜p = (Some 12,Raised 15)⌝ ∗ hold 2 ∗ hold 12 ∗
      hold 12 ∗ installed (Installed b,2) (Some 15)).
  Proof.
    iApply (reread_missing runtime hold 22 (entry accept) accept b).
    iApply (public_hook_query accept ptr syms retain Hkeep γ δ 22 (or_intror eq_refl)).
  Qed.

  Lemma compiled_unmatched :
    hold 2 -∗ hold 6 -∗ installed (Installed true,0) None -∗
    run (client false) (2,6) (λ p, ⌜p = (None,Raised 7)⌝ ∗ hold 2 ∗ hold 6 ∗
      installed (Replaced,0) (Some 7)).
  Proof.
    iApply (first_error runtime hold 22 (entry false)).
    iApply (public_hook_query false ptr syms retain Hkeep γ δ 22 (or_intror eq_refl)).
  Qed.
End Queries.
