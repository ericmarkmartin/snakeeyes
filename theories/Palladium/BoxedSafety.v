From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language StackWP StackGraph StackProgram FrameTrace
  SavedGlobalModel BoxedModel BoxedHeap BoxedProgram BoxedSupport BoxedTyping.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

(* Initialize the cache, error reserve and all argument roots, then
   link either implementation. No saved root for target is preallocated. *)
Theorem boxed_stack_safe opt mode w :
  adequate (Λ := stack_language (boxed_program opt mode)) NotStuck
    (Dispatching 10 length_args []) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit (boxed_calls opt mode) integer_heap 10 length_args w out σ.1).
Proof.
  apply (graph_stack_safe (boxed_program opt mode) (boxed_calls opt mode) integer_heap
    resources integer_extra _ _ _ integer_reserve).
  - apply integer_closed.
  - constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain [9;11]).
    constructor; first by exists (global_plain [4;11]).
    constructor; [by exists global_receiver|constructor].
  - by iIntros (γ) "H _ Hreserve"; iFrame.
  - intros Hinv γ δ.
    apply (link_graph_stack (boxed_dispatch opt) (boxed_api mode) boxed_bodies 7 γ integer_heap
      (integer_extra γ) δ).
    + apply boxed_native.
    + intros w'. by exists (global_plain []).
    + by iIntros (w') "$".
    + apply boxed_ready.
Qed.
