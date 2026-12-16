From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack
  Participants NativeStack CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition FrameChecked StackWP StackGraph
  StackProgram NestedCalls NestedGraph.

Local Open Scope nat_scope.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state unit nat)].

(* No address, C frame or implementation choice enters this proof.
   The client needs live code, inputs and a reserve for the error. *)
Definition client_exit depth fails out (s : unit * option nat) :=
  out = nested_result fails ∧ s.2 = pending out ∧
  heap_closed (nest_heap depth s.1) ∧
  Forall (live (nest_heap depth s.1)) [exit_identity out;13;10;thunk_id depth].

Theorem client_safe depth fails :
  adequate (Λ:=stack_language (nested_program depth fails)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (tt,None) (client_exit depth fails).
Proof.
  pose (p := nested_program depth fails).
  pose (m := stack_semantics p).
  pose (xs := [10;thunk_id depth]).
  have Hsafe : adequate (Λ:=stack_language p) NotStuck (Dispatching 13 xs []) (tt,None)
      (λ r s, s.2 = pending r ∧ stack_graph_exit m (nest_heap depth) 13 xs tt r s.1).
  { apply (graph_stack_safe p m (nest_heap depth) resources (λ γ _ _,root γ 7) _ _ _ [7]).
    - apply nest_closed.
    - constructor; [apply nest_live; lia|apply nest_inputs].
    - iIntros (γ) "_ _ [H _]". by iFrame.
    - intros Hinv γ δ. apply (link_graph_stack (route_at depth) nested_api
        (nested_bodies depth fails) 7 γ (nest_heap depth) (λ _ _, root γ 7) δ).
      + intros f ys w k. apply nested_arity.
      + intros w. apply nest_live. lia.
      + by iIntros (w) "$".
      + intros key f ys w Hsel.
        destruct (nest_checks depth fails key f ys w Hsel) as [Hcode Hlive].
        by apply (checked_on_stack nested_api γ (nest_heap depth) (λ _ _, root γ 7)
          (route_at depth) (nested_bodies depth fails) (callbacks (reject_call 7))). }
  destruct Hsafe as [Hpost Hsafe]. constructor; last done.
  intros rest [[] err] r Hrun. destruct (Hpost rest _ r Hrun) as (He & Hcall & Hgraph).
  apply (nested_exact depth fails r) in Hcall. exact (conj Hcall (conj He Hgraph)).
Qed.
