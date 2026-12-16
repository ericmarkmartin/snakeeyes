From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language StackWP StackGraph StackProgram FrameTrace
  SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport SavedGlobalTyping.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

(* The graph starts from the function and its arguments. The private
   representation owns record facts, but no artificial reserve root
   for picker 5. Ordinary expression evaluation must retain it. *)
Theorem global_stack_safe w :
  adequate (Λ := stack_language binding_program) NotStuck (Dispatching 10 outer_args []) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit binding_calls binding_heap 10 outer_args w out σ.1).
Proof.
  apply (graph_stack_safe binding_program binding_calls binding_heap resources
    global_extra _ _ _ []).
  - apply binding_closed.
  - constructor; first by exists (global_plain [9;11]).
    constructor; first by exists (global_plain [4;11]).
    constructor; first by exists global_receiver.
    constructor; [by exists (global_plain [])|constructor].
  - by iIntros (γ) "H _ _"; iFrame.
  - intros Hinv γ δ.
    apply (link_graph_stack global_dispatch binding_api global_bodies 7 γ binding_heap
      (global_extra γ) δ).
    + apply global_native.
    + intros w'. by exists (global_plain []).
    + by iIntros (w') "$".
    + apply global_ready.
Qed.
