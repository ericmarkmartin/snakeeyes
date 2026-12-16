From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing.
From SnakeEyes.Palladium Require Import SuspendedRoots SavedGlobalModel SavedGlobalGraph
  SavedGlobalSteps.

Local Notation changed := (binding_heap EchoInstalled).
Local Notation saved := (suspended_roots (after_switch 5)).

Lemma captured_roots : saved = [2;5;12;3;2;12].
Proof. reflexivity. Qed.

(* Only the callee root differs. In both snapshots the namespace
   already points at Echo. The same code, receiver, inputs and
   name literal remain protected, including their aliases. *)
Theorem picker_root_matters rs :
  rooted changed rs -> 5 ∉ rs ->
  live (sweep changed (rs ⊎ list_to_set_disj saved)) 5 ∧
  ¬ live (sweep changed (rs ⊎ list_to_set_disj [2;12;3;2;12])) 5.
Proof.
  intros Hr Habsent.
  have Hvalid : Forall (live changed) saved.
  { rewrite captured_roots. constructor; first by exists global_receiver.
    constructor; first by exists (global_plain [6]).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain [4;11]).
    constructor; first by exists global_receiver.
    constructor; [by exists (global_plain [])|done]. }
  have Hmore (xs : list nat) : xs ⊆ saved ->
    rooted changed (rs ⊎ list_to_set_disj xs).
  { intros Hsub x. rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
    intros [Hx|Hx]; first by apply Hr. eapply Forall_forall; first exact Hvalid.
    by apply Hsub. }
  split.
  - apply picker_sweep; first by apply Hmore.
    rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj captured_roots. set_solver.
  - rewrite picker_sweep; last by apply Hmore; rewrite captured_roots; set_solver.
    rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj. set_solver.
Qed.

(* A collector can run under the exact suspended caller ledger.
   The machine's trace itself contains no extra collection step. *)
Lemma collect_while_suspended `{!objectsG Σ nat} γ rs :
  tracing_state γ changed rs -∗ list_roots γ saved ==∗
    tracing_state γ (sweep changed rs) rs ∗ retired_facts γ (candidates changed rs) ∗
    list_roots γ saved ∗ ⌜live (sweep changed rs) 5⌝.
Proof.
  iIntros "H Hrefs". iMod (sweep_suspended _ _ _ (after_switch 5) with "H Hrefs")
    as "(H & Hdead & Hrefs & %Hlive)".
  iModIntro. iFrame. iPureIntro. eapply Forall_forall; first exact Hlive.
  rewrite captured_roots. set_solver.
Qed.
