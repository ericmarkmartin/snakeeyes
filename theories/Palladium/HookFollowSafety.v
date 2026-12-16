From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph Result Effects Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Lockstep ExpressionTransition DispatchFollow
  FollowGraph GetterHeap HookStackGraph HookStackProgram HookStackTyping HookStackLink
  HookStackSafety HookFollow.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state hook_state nat)].

Definition query_roots c := use_roots 22 2 (query_input c).
Definition query_exit c accept abort out u :=
  out = query_out c accept abort ∧ u = query_state c accept abort ∧
  heap_closed (hooked_heap u) ∧
  Forall (live (hooked_heap u)) (query_roots c out) ∧
  retired_edges u (list_to_set_disj (query_roots c out)).

Lemma query_live c w : Forall (live (hooked_heap w)) [22;2;query_input c].
Proof. by apply check_roots_exact; destruct c. Qed.

Theorem query_safe c accept abort :
  let p := hooked_stack accept in
  adequate (Λ:=sequential_language (use_stack p 22 2)) NotStuck
    (use_start p 22 2 (query_input c)) ((Installed abort,0),None)
    (λ out σ, σ.2 = pending out.2 ∧ query_exit c accept abort out σ.1).
Proof.
  intros p.
  have Hsafe := follow_graph_safe p (hooked_semantics accept) hooked_heap
    22 2 (query_input c) (Installed abort,0) resources hook_extra []
    (hooked_closed _) (query_live _ _) ltac:(by iIntros (γ) "H _ _"; iFrame)
    (λ Hinv γ δ, linked_hooks accept γ δ).
  destruct Hsafe as [Hdone Hsteps]. constructor; last done.
  intros rest [u e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hrel & Hheap & Hlive).
  split; first done. destruct (proj1 (query_exact accept c abort r u) Hrel) as [-> ->].
  repeat (split; first done). by apply after_sweep.
Qed.

(* When a descriptor comes back as the saved name, the second lookup
   raises TypeError. The descriptor survives through the error because
   it is still owned by the client. The old fallback has no such loan. *)
Theorem descriptor_retained accept out u :
  query_exit TryField accept false out u ->
  let heap := hooked_heap u in
  let inputs := [22;2;6;31] in
  out = (Some 14,Raised 31) ∧
  live (sweep heap (list_to_set_disj (query_roots TryField out))) 14 ∧
  ¬ live (sweep heap (list_to_set_disj (query_roots TryField out))) 27 ∧
  ¬ live (sweep heap (list_to_set_disj inputs)) 14.
Proof.
  intros (-> & -> & _ & _ & Hsaved). intros heap inputs.
  destruct Hsaved as [H27 H14]. split; first done.
  split; first by apply (H14 eq_refl); rewrite elem_of_list_to_set_disj; right; right; right; right; left.
  split.
  - intros H. apply (H27 eq_refl) in H. rewrite elem_of_list_to_set_disj in H.
    change (27 ∈ [22;2;6;31;14]) in H. rewrite !elem_of_cons elem_of_nil in H.
    by destruct H as [H|[H|[H|[H|[H|H]]]]].
  - have Hl : Forall (live heap) inputs by apply check_roots_exact.
    intros H. apply (proj2 (after_sweep _ _ Hl) eq_refl) in H.
    rewrite elem_of_list_to_set_disj /inputs !elem_of_cons elem_of_nil in H.
    by destruct H as [H|[H|[H|[H|H]]]].
Qed.
