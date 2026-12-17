From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing
  Result Effects Attributes Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackGraph StackRuns
  GetterHeap GetterProgram GetterOutcome GetterTyping DoubleRead DoubleReadResults DoubleReadLink.

Import Reads.
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat)].
Local Notation machine first := (stack_language (stack first)).

Definition reader_id (alias : bool) := if alias then 22 else 3.
Definition double_result (first alias : bool) w :=
  if alias then Returned (if first then 2 else 6) else read_outcome (negb first) w.
Definition double_after (alias : bool) w := if alias then w else Replaced.
Definition caller_roots alias out := [exit_identity out;24;22;reader_id alias;2].

(* No external roots or traceback keep the old descriptor alive in
   this graph. It can survive through the receiver's class, through
   the selected result, or through neither. *)
Lemma sweep_after_double alias w out :
  Forall (live (access_heap w)) (caller_roots alias out) ->
  (live (sweep (access_heap w) (list_to_set_disj (caller_roots alias out))) 14 <->
    current_field w = 14 ∨ exit_identity out = 14).
Proof.
  intros Hall.
  have Hroots : rooted (access_heap w) (list_to_set_disj (caller_roots alias out)).
  { intros x. rewrite elem_of_list_to_set_disj. by apply Forall_forall. }
  destruct w as [abort|].
  - split; first by left. intros _. rewrite sweep_live //; last apply access_closed.
    eapply ReachEdge with (x := 1) (d := owner_record (Installed abort)); last first.
    + right. left. by exists read_key.
    + done.
    + eapply ReachEdge with (x := 2) (d := shadow_record); last by left; left.
      * apply ReachRoot. rewrite elem_of_list_to_set_disj /caller_roots !elem_of_cons. naive_solver.
      * done.
  - rewrite descriptor_sweep // elem_of_list_to_set_disj /caller_roots
      !elem_of_cons elem_of_nil. destruct alias; cbn; naive_solver.
Qed.

Local Notation start alias := (Dispatching 24 [22;reader_id alias;2] []).

Theorem double_read_safe first alias w :
  let answer := double_result first alias w in
  let final := double_after alias w in
  adequate (Λ:=machine first) NotStuck (start alias) (w,None)
    (λ out σ, out = answer ∧ σ = (final,pending out) ∧
      heap_closed (access_heap σ.1) ∧
      class_field (access_heap σ.1) (λ _, []) 2 read_key = Some (current_field final) ∧
      field_at (access_heap σ.1) 2 read_key = Some 13 ∧
      Forall (live (access_heap σ.1)) (caller_roots alias out) ∧
      (live (sweep (access_heap σ.1) (list_to_set_disj (caller_roots alias out))) 14 <->
        (alias = true ∧ w ≠ Replaced) ∨
        (alias = false ∧ first = true ∧ w = Installed false))) ∧
  stack_terminates (stack first) (start alias) (w,None) answer final.
Proof.
  intros answer final.
  have Hresult : ∀ r t,
     calls first 24 [22;reader_id alias;2] w r t <-> r = answer ∧ t = final.
  { destruct alias; [apply alias_reader|apply chosen_read]. }
  split; last by rewrite call_termination; apply Hresult.
  have Hgood : adequate (Λ:=machine first) NotStuck (start alias) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit (semantics first) access_heap 24 [22;reader_id alias;2] w out σ.1).
  { apply (graph_stack_safe (stack first) (semantics first) access_heap resources access_extra _ _ _ []).
    - apply access_closed.
    - by apply check_roots_exact; destruct alias.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ δ. apply double_read_linked. }
  destruct Hgood as [Hdone Hsteps]. constructor; last done.
  intros rest [u e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hrun' & Hclosed & Hlive).
  cbn [fst snd] in He,Hrun',Hclosed,Hlive.
  apply Hresult in Hrun' as [-> ->]. subst e.
  split; first done. split; first done. split; first done.
  split; first done. split; first done. split; first done.
  rewrite (sweep_after_double alias _ _ Hlive). clear - w first alias.
  destruct w as [[|]|], first, alias; cbn; naive_solver.
Qed.
