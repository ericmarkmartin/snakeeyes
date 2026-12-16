From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Collection Tracing CallStack.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl
  SuspendedRoots StackWP ForcedSteps SavedGlobalModel SavedGlobalGraph SavedGlobalProgram
  BlockControl BlockCapture BlockCaptureSteps BlockCaptureTrace.

Local Notation changed := (binding_heap EchoInstalled).
Local Notation saved refresh := (suspended_roots (switch_slot 5 refresh).1).

Example switch_local_roots refresh :
  saved refresh = [12;5;3;2;12].
Proof. reflexivity. Qed.

(* The callback result 2 occurs twice on the stack, once as a
   freshly stored local, and once as the original parameter x. *)
Example echo_repeated_roots f callee :
  suspended_roots (echo_slot f callee).1 = [2;2;callee;12;2;f;3;2;12].
Proof. reflexivity. Qed.

Lemma picker_local_matters refresh rs :
  rooted changed rs -> 5 ∉ rs ->
  live (sweep changed (rs ⊎ list_to_set_disj (saved refresh))) 5 ∧
  ¬ live (sweep changed (rs ⊎ list_to_set_disj [12;3;2;12])) 5.
Proof.
  intros Hr Habsent. rewrite switch_local_roots.
  have Hlive : Forall (live changed) [12;5;3;2;12].
  { constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain [6]).
    constructor; first by exists (global_plain [4;11]).
    constructor; first by exists global_receiver.
    constructor; [by exists (global_plain [])|done]. }
  have Hmore (xs : list nat) : xs ⊆ [12;5;3;2;12] ->
    rooted changed (rs ⊎ list_to_set_disj xs).
  { intros Hsub x. rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
    intros [Hx|Hx]; first by apply Hr. eapply Forall_forall; first exact Hlive.
    by apply Hsub. }
  split.
  - apply picker_sweep; first by apply Hmore.
    rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj. set_solver.
  - rewrite picker_sweep; last by apply Hmore; set_solver.
    rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj. set_solver.
Qed.

(* At this exact prefix, switch has changed the namespace but the
   outer frame has not yet resumed. A collector can sweep under its
   stored roots on either exit, including the exceptional exit. *)
Theorem capture_sweep_point `{!objectsG Σ nat} refresh abort γ rs :
  let w := original_binding abort in
  let out := switch_answer w in
  let k := switch_slot 5 refresh in
  forced (stack_sequence (capture_program refresh)) (if abort then 13 else 14)
    (Dispatching 10 outer_args []) (w,None)
    (Returning out [suspended_block k]) (EchoInstalled,pending out) ∧
  (tracing_state γ changed rs -∗ list_roots γ (suspended_roots k.1) ==∗
    tracing_state γ (sweep changed rs) rs ∗ retired_facts γ (candidates changed rs) ∗
    list_roots γ (suspended_roots k.1) ∗ ⌜live (sweep changed rs) 5⌝).
Proof.
  intros w out k. split.
  - unfold out, w, k. destruct abort; [exact (capture_mutation refresh PickAndRaise)|
      exact (capture_mutation refresh PickInstalled)].
  - iIntros "Hs Hrefs". iMod (sweep_suspended _ _ _ k.1 with "Hs Hrefs")
      as "(Hs & Hdead & Hrefs & %Hlive)".
    iModIntro. iFrame. iPureIntro. eapply Forall_forall; first exact Hlive.
    unfold k. rewrite switch_local_roots. set_solver.
Qed.
