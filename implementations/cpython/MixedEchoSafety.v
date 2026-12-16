From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Lookup HookOverride
  NativeExamples CallStack.
From SnakeEyes.Iris Require Import Ownership Tracing RootList GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP TokenAdequacy
  ExpressionHookOwnership ExpressionGraph StackWP StackCallbacks CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedSafety.
From SnakeEyes.CPython Require Import Increment ReferenceCounts EchoAdequacy MixedEcho.

Local Open Scope nat_scope.

Definition echo_roots (x : nat) extra : gmultiset nat :=
  list_to_set_disj (x :: 13 :: 14 :: 15 :: extra).

Section Safety.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable model : lookup_model hook_world nat unit.
  Local Notation p := (mixed_program ptr syms model).
  Variable x : nat.
  Variable n : Z.
  Variable tail : val.
  Variable outside : object_heap nat -> nat -> nat.
  Local Notation object := (address_of ptr x).
  Local Notation before extra := (echo_roots x extra).
  Local Notation after extra := (before extra ⊎ {[+ x +]}).
  Local Notation refs w rs := (external_count outside (field_heap w) x + multiplicity x rs).

  (* The input can alias the caller, its code or the Echo extension.
     The postcondition counts each occurrence, including the new result.
     Only the argument's count word and its tail are represented in C. *)
  Definition echo_observation w log extra (out : api_result nat nat)
      (s : machine_state (observed * state) nat) :=
    out = Returned x ∧ s.2 = None ∧ s.1.1 = (w,log) ∧
    counted_result object n tail (val_of_loc object) s.1.2 ∧
    count_matches (refs w (after extra)) (incremented n) ∧
    2 ≤ multiplicity x (after extra).

  Theorem counted_echo_safe w log extra σ :
    adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc object))
      σ (counted_result object n tail) ->
    heap_closed (field_heap w) ->
    Forall (live (field_heap w)) (x :: 13 :: 14 :: 15 :: extra) ->
    count_matches (refs w (before extra)) n ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching 13 [15;x] [])
      (((w,log),σ),None) (echo_observation w log extra).
  Proof.
    intros Hsafe Hclosed Hlive Hcount.
    apply (token_adequacy (stack_language p) mixed_Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
    iMod (bootstrap_graph (field_heap w) (before extra) Hclosed)
      as (γ) "([Hs _] & _ & Hroots)".
    { intros y Hy. rewrite /echo_roots elem_of_list_to_set_disj in Hy.
      rewrite Forall_forall in Hlive. by apply Hlive. }
    iEval (rewrite /echo_roots roots_from_multiset list_roots_cons) in "Hroots".
    iDestruct "Hroots" as "[Hx Hothers]".
    iPoseProof (wp_counted_caller ptr syms model x n tail σ Hsafe δ γ
      (before extra) outside w log Hcount with "Ht Hs Hx") as "Hrun".
    iModIntro. iApply "Hrun". iIntros (r) "H".
    iDestruct "H" as (u) "[Ht Hresult]".
    iDestruct "Hresult" as "(%Hresult & Hs & Hx & Hnew)".
    destruct Hresult as (Hr & Hu & Hword & Hmatches).
    iDestruct (aliases_count with "Hs Hx Hnew") as %Htwice.
    subst r. iApply (wp_finish p δ u with "Ht"). iIntros "Ht".
    iExists (u,None). iFrame "Ht". iPureIntro.
    split; first done. split; first done. split; first done. split; first done. by split.
  Qed.
End Safety.
