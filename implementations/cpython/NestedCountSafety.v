From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects CallStack.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Iris Require Import Ownership RootList GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP TokenAdequacy
  StackWP CallerWP ExpressionGraph NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge NestedExecution.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy
  NestedBinding NestedStack CountedCall CountedNesting NestedRoots NoArgsSteps.

Local Open Scope nat_scope.

Definition counted_Σ : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state ((unit * list nat) * state) nat)].

Definition nested_observation depth ptr n tail log (r : api_result nat nat)
    (s : machine_state ((unit * list nat) * state) nat) :=
  r = Returned 11 ∧ s.2 = None ∧ s.1.1 = (tt,log) ∧
  counted_result (address_of ptr 11) n tail (val_of_loc (address_of ptr 11)) s.1.2 ∧
  count_matches 2 (incremented n) ∧
  2 ≤ multiplicity 11 (nested_pins depth ⊎ {[+ 11 +]}).

(* The generated relay at each depth is suspended around the actual
   nested call. Its return frees exactly one frame. At the outermost
   exit no pending frees remain between the observed count and the
   physical heap. *)
(* Clients of the chain lemma may carry an extra observation of the
   final C state through the same Iris proof of object ownership. *)
Definition on_reply {Σ} (check : api_result nat nat -> state -> Prop)
    (post : api_result nat nat -> (unit * list nat) * state -> iProp Σ)
    r (u : (unit * list nat) * state) :=
  (⌜check r u.2⌝ ∗ post r u)%I.

Lemma adequate_project {Λ} e σ P Q :
  adequate (Λ:=Λ) NotStuck e σ (λ r s, P r s ∧ Q r s) ->
  adequate (Λ:=Λ) NotStuck e σ Q.
Proof.
  intros [Hres Hsafe]. constructor; last done.
  intros rest τ v Hrun. exact (proj2 (Hres _ _ _ Hrun)).
Qed.

Theorem counted_entry_observed imports reject depth ptr syms start n tail log
    (check : api_result nat nat -> state -> Prop) :
  (∀ `{!invGS counted_Σ, !objectsG counted_Σ nat,
        !ghost_varG counted_Σ (machine_state ((unit * list nat) * state) nat)} δ γ,
    machine_token (Id:=nat) δ (((tt,log),start),None) -∗
    object_store γ (nest_heap depth tt) (nested_pins depth) ∗ root γ 11 -∗
    run (stack_call (open_chain_with depth false ptr syms imports reject) δ)
      (13,[10;thunk_id depth]) (frame_reply δ (on_reply check (after_retain ptr γ (nest_heap depth tt)
        (nested_pins depth) (λ _ _, 0) 11 n (tt,log)
        (unwinds [] (counted_result (address_of ptr 11) n tail)))))) ->
  adequate (Λ:=stack_language (open_chain_with depth false ptr syms imports reject)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (λ r s, check r s.1.2 ∧ nested_observation depth ptr n tail log r s).
Proof.
  intros Hentry.
  pose (p := open_chain_with depth false ptr syms imports reject).
  pose (graph := nest_heap depth tt).
  pose (roots := nested_pins depth).
  apply (token_adequacy (stack_language p) counted_Σ).
  iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
  iMod (bootstrap_graph graph roots (nest_closed depth tt) (nested_live depth))
    as (γ) "([Hs _] & _ & Hroots)".
  iEval (rewrite /roots /nested_pins roots_from_multiset list_roots_cons) in "Hroots".
  iDestruct "Hroots" as "[Hx Hothers]".
  iPoseProof (Hentry _ _ _ δ γ with "Ht [$Hs $Hx]") as "Hrun".
  iModIntro. iApply "Hrun". iIntros (r) "H".
  iDestruct "H" as (u) "(Ht & %Hcheck & H)". iDestruct "H" as "(%H & Hs & Hx & Hnew)".
  destruct H as (-> & Hu & Hword & Hcount).
  rewrite unwinds_nil in Hword.
  iDestruct (aliases_count with "Hs Hx Hnew") as %Htwice.
  iApply (wp_finish p δ u with "Ht"). iIntros "Ht".
  iExists (u,None). iFrame "Ht". iPureIntro. split; first exact Hcheck.
  rewrite multiplicity_disj_union multiplicity_singleton_eq Nat.add_1_r Nat.add_succ_r
    /graph /roots initial_nested_count in Hcount.
  split; first done. split; first done. split; first exact Hu. split; first exact Hword.
  split; [exact Hcount|exact Htwice].
Qed.

Theorem counted_entry_safe imports reject depth ptr syms start n tail log :
  (∀ `{!invGS counted_Σ, !objectsG counted_Σ nat,
        !ghost_varG counted_Σ (machine_state ((unit * list nat) * state) nat)} δ γ,
    machine_token (Id:=nat) δ (((tt,log),start),None) -∗
    object_store γ (nest_heap depth tt) (nested_pins depth) ∗ root γ 11 -∗
    run (stack_call (open_chain_with depth false ptr syms imports reject) δ)
      (13,[10;thunk_id depth]) (frame_reply δ (after_retain ptr γ (nest_heap depth tt)
        (nested_pins depth) (λ _ _, 0) 11 n (tt,log)
        (unwinds [] (counted_result (address_of ptr 11) n tail))))) ->
  adequate (Λ:=stack_language (open_chain_with depth false ptr syms imports reject)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (nested_observation depth ptr n tail log).
Proof.
  intros Hentry. eapply (adequate_project _ _ (λ _ _, True)).
  apply (counted_entry_observed imports reject depth ptr syms start n tail log (λ _ _, True)).
  intros G O M δ γ. iIntros "Ht Hready".
  iPoseProof (Hentry G O M δ γ with "Ht Hready") as "H".
  iApply (run_wand with "H"). iIntros (r) "H".
  iDestruct "H" as (u) "[Ht H]". iExists u. rewrite /on_reply. by iFrame.
Qed.

Theorem counted_chain_safe site depth ptr syms start n tail log :
  counted_link_at site ptr syms start n tail -> count_matches 1 n ->
  adequate (Λ:=stack_language (chain_program depth false ptr syms site)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (nested_observation depth ptr n tail log).
Proof.
  intros Hlink Hn. apply (counted_entry_safe (chain_imports ptr syms site) chain_default).
  intros G O M δ γ.
  refine (invoke_chain depth ptr syms start n tail site Hlink δ γ (nest_heap depth tt)
    (nested_pins depth) (λ _ _, 0) log _ _ _ (suspend_empty start)).
  by rewrite initial_nested_count.
Qed.

Corollary counted_nested_safe depth ptr syms start n tail log :
  counted_link ptr syms start n tail -> count_matches 1 n ->
  adequate (Λ:=stack_language (nested_methods depth false ptr syms)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),start),None)
    (nested_observation depth ptr n tail log).
Proof. apply (counted_chain_safe None). Qed.
