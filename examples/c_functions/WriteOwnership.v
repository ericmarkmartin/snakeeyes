From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding ExpressionTransition
  ManagerAssets PublicBinding Phases PhaseWP StatementSlots StatementLink CatchHeap
  CatchHeapWP CatchProgram SuiteOwnership AssignProgram AssignOwnership.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CallbackGraph CatchBindings CatchContract NestedHandler SuiteClient WriteVerification.

Local Open Scope nat_scope.

Section Binding.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)}.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation rt := (managed_runtime γ η δ catch_public (catch_resources syms γ) catch_scope).
  Local Notation visible := (public_state erase (installed syms) rt).
  Local Notation reserve := (λ v:catch_memory, (⌜installed syms v⌝%I : iProp Σ)).
  Local Notation residual := (after_scope η δ catch_scope reserve).
  Definition write_private := public_state erase (installed syms) residual.

  Lemma generated_exposes :
    exposes_store γ catch_heap [] visible write_private.
  Proof.
    apply (public_store γ catch_heap [] erase (installed syms) rt residual).
    apply (managed_store γ η δ catch_public (catch_resources syms γ) catch_scope reserve).
    by intros v.
  Qed.

  (* The actual state of the generated job, including its history and
     C memory, is still available. Each call must use this very token. *)
  Lemma saved_private w e :
    write_private w e ⊣⊢
    ∃ v : catch_memory, ⌜erase v = w ∧ installed syms v⌝ ∗
      machine_token δ (v,e) ∗ handler_control η catch_scope.
  Proof.
    iSplit.
    - iDestruct 1 as (v Hv) "(Ht & Hs & _)". iExists v. by iFrame.
    - iDestruct 1 as (v [Hw Hv]) "[Ht Hs]". iExists v. rewrite /after_scope. by iFrame.
  Qed.

  Theorem compiled_write_owned c :
    list_roots γ (fixed_slots write_identity catch_table) -∗
    list_roots γ (write_args c) -∗ visible unlinked None -∗
    job_wp δ (generated_suite ptr syms write_code (write_args c)) (slot_owned γ write_private c).
  Proof.
    iApply (wp_slot_owned γ δ visible write_private (generated_suite ptr syms write_code) c
      generated_exposes with "[]"). iApply (write_generated_wp ptr syms c γ η δ).
  Qed.
End Binding.
