From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects CallStack.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Iris Require Import Ownership RootList GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP TokenAdequacy
  StackWP CallerWP ExpressionGraph NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge NestedExecution.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy
  NestedBinding NestedStack NestedCountSafety NestedRoots NoArgsSteps ErrorNesting.

Local Open Scope nat_scope.

(* In this program object 11 belongs to the outer caller. The last
   thunk borrows 10 and 8 instead. Echo remains installed and pinned.
   The fallback supplies its reference to the pending exception. *)
Definition failure_pins depth : gmultiset nat :=
  list_to_set_disj (7 :: 10 :: 8 :: 11 :: caller_pins depth).

Lemma failure_live depth x : x ∈ failure_pins depth -> live (nest_heap depth tt) x.
Proof.
  rewrite /failure_pins elem_of_list_to_set_disj !elem_of_cons.
  intros [->|[->|[->|H]]]; try (apply nest_live; lia).
  apply nested_live. by rewrite /nested_pins elem_of_list_to_set_disj !elem_of_cons.
Qed.

Lemma failure_count depth :
  external_count (λ _ _, 0) (nest_heap depth tt) 11 + multiplicity 11 (failure_pins depth) = 1.
Proof.
  change (external_count (λ _ _, 0) (nest_heap depth tt) 11 +
    multiplicity 11 ({[+ 7 +]} ⊎ ({[+ 10 +]} ⊎ ({[+ 8 +]} ⊎ nested_pins depth))) = 1).
  pose proof (initial_nested_count depth) as H.
  revert H. generalize (nested_pins depth). intros rest H.
  rewrite !multiplicity_disj_union !multiplicity_singleton_ne; done.
Qed.

Definition error_observation depth ptr n tail log (r : api_result nat nat)
    (s : machine_state ((unit * list nat) * state) nat) :=
  r = Raised 7 ∧ s.2 = Some 7 ∧ s.1.1 = (tt,log) ∧
  bytes_at (address_of ptr 11) (ref_data n tail) s.1.2 ∧
  count_matches (external_count (λ _ _, 0) (nest_heap depth tt) 11 +
    multiplicity 11 (failure_pins depth)) n ∧
  live (nest_heap depth tt) 7.

Theorem error_entry_observed imports reject depth ptr syms start n tail log
    (check : api_result nat nat -> state -> Prop) :
  count_matches 1 n ->
  (∀ `{!invGS counted_Σ, !objectsG counted_Σ nat,
        !ghost_varG counted_Σ (machine_state ((unit * list nat) * state) nat)} δ γ,
    machine_token (Id:=nat) δ (((tt,log),start),None) -∗
    failure_resources γ (nest_heap depth tt) (failure_pins depth) -∗
    run (stack_call (open_chain_with depth true ptr syms imports reject) δ)
      (13,[10;thunk_id depth]) (frame_reply δ (on_reply check (failed ptr n tail γ
        (nest_heap depth tt) (failure_pins depth) log [])))) ->
  adequate (Λ:=stack_language (open_chain_with depth true ptr syms imports reject)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (λ r s, check r s.1.2 ∧ error_observation depth ptr n tail log r s).
Proof.
  intros Hn Hentry.
  pose (p := open_chain_with depth true ptr syms imports reject).
  pose (graph := nest_heap depth tt).
  pose (roots := failure_pins depth).
  apply (token_adequacy (stack_language p) counted_Σ).
  iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
  iMod (bootstrap_graph graph roots (nest_closed depth tt) (failure_live depth))
    as (γ) "([Hs _] & _ & Hroots)".
  iEval (rewrite /roots /failure_pins roots_from_multiset !list_roots_cons) in "Hroots".
  iDestruct "Hroots" as "(He & Hrelay & Hbad & Hx & Hothers)".
  iPoseProof (Hentry _ _ _ δ γ with "Ht [$Hs $Hx $He]") as "Hrun".
  iModIntro. iApply "Hrun". iIntros (r) "H".
  iDestruct "H" as (u) "(Ht & %Hcheck & H)". iDestruct "H" as "(%H & Hs & Hx & He)".
  destruct H as (-> & Hu & Hword). rewrite unwinds_nil in Hword.
  iDestruct (root_live with "Hs He") as %Hlive.
  iApply (wp_finish p δ u with "Ht"). iIntros "Ht".
  iExists (u,Some 7). iFrame "Ht". iPureIntro. split; first exact Hcheck.
  unfold error_observation. rewrite failure_count. by split_and!.
Qed.

Theorem error_entry_safe imports reject depth ptr syms start n tail log :
  count_matches 1 n ->
  (∀ `{!invGS counted_Σ, !objectsG counted_Σ nat,
        !ghost_varG counted_Σ (machine_state ((unit * list nat) * state) nat)} δ γ,
    machine_token (Id:=nat) δ (((tt,log),start),None) -∗
    failure_resources γ (nest_heap depth tt) (failure_pins depth) -∗
    run (stack_call (open_chain_with depth true ptr syms imports reject) δ)
      (13,[10;thunk_id depth]) (frame_reply δ (failed ptr n tail γ
        (nest_heap depth tt) (failure_pins depth) log []))) ->
  adequate (Λ:=stack_language (open_chain_with depth true ptr syms imports reject)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (error_observation depth ptr n tail log).
Proof.
  intros Hn Hentry. eapply (adequate_project _ _ (λ _ _, True)).
  apply (error_entry_observed imports reject depth ptr syms start n tail log (λ _ _, True)); first done.
  intros G O M δ γ. iIntros "Ht Hready".
  iPoseProof (Hentry G O M δ γ with "Ht Hready") as "H".
  iApply (run_wand with "H"). iIntros (r) "H".
  iDestruct "H" as (u) "[Ht H]". iExists u. rewrite /on_reply. by iFrame.
Qed.

Theorem counted_chain_error site depth ptr syms start n tail log :
  counted_link_at site ptr syms start n tail -> count_matches 1 n ->
  adequate (Λ:=stack_language (chain_program depth true ptr syms site)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (error_observation depth ptr n tail log).
Proof.
  intros Hlink Hn. apply (error_entry_safe (chain_imports ptr syms site) chain_default); first done.
  intros G O M δ γ. exact (error_chain depth ptr syms site start n tail Hlink δ γ
    (nest_heap depth tt) (failure_pins depth) log _ _ (suspend_empty start)).
Qed.
