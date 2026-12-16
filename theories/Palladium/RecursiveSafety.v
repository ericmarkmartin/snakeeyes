From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language StackWP StackGraph StackProgram
  RecursiveModel RecursiveBody RecursiveTyping.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state descent nat)].

(* This proof never inspects a recursion bound. The error object has
   its own reserve root, distinct from the pending root acquired on
   BadCall. The graph keeps code, names and descriptor targets live. *)
Theorem next_safe w :
  adequate (Λ := stack_language next_program) NotStuck (Dispatching 3 [2] []) (w,None)
    (λ out σ, σ.2 = pending out ∧ stack_graph_exit next_calls next_heap 3 [2] w out σ.1).
Proof.
  apply (graph_stack_safe next_program next_calls next_heap resources
    (λ γ _ _, root γ 7) _ _ _ [7]).
  - apply next_closed.
  - constructor; first by exists next_object.
    constructor; first by exists next_function.
    constructor; [by exists next_subject|constructor].
  - iIntros (γ) "_ _ [H _]". by iFrame.
  - intros Hinv γ δ.
    apply (link_graph_stack next_dispatch next_api next_bodies 7 γ next_heap
      (λ _ _, root γ 7) δ).
    + apply next_dispatch_native.
    + intros w'. by exists next_object.
    + by iIntros (w') "$".
    + apply next_ready.
Qed.
