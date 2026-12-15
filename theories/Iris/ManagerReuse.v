From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace ManagerSweep ManagerSnapshot ManagerRetirement.
From SnakeEyes.Runtime Require Import ManagerCases Attributes.

Section Twice.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation trace := (manager_trace policy script γ η ρ).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (s : handler_stack Id)
    (err : option Id) (x : Id).

  (* A retained reference permits another invocation after collection.
     The second call must perform fresh lookup in the surviving graph. *)
  Lemma invoke_twice s h rs x :
    let first := manager_run policy script x h in
    let retained := rs ⊎ {[+ x +]} in
    let live := sweep first.2 retained in
    let second := manager_run policy script x live in
    let err := pending_error second.1 in
    let roots := with_indicator rs err in
    pending_error first.1 = None ->
    root γ x -∗ trace s h retained None ==∗
    trace s (sweep second.2 roots) rs err ∗
    retired_facts γ (candidates first.2 retained) ∗ retired_facts γ (candidates second.2 roots).
  Proof.
    iIntros (first retained live second err roots Hfirst) "Hx Hw".
    iMod (duplicate_manager with "Hx Hw") as "(Hx & Hkeep & Hw)".
    iMod (execute_manager_trace policy script γ η ρ s h retained x with "Hx Hw") as "Hw".
    iEval (fold first; rewrite Hfirst) in "Hw".
    iMod (sweep_trace with "Hw") as "[Hw Hdead]".
    iMod (execute_and_sweep policy script γ η ρ s live rs x with "Hkeep Hw") as "[Hw Hdead2]".
    by iFrame.
  Qed.
End Twice.

(* The first invocation suppresses the body error. The second sees the
   replacement method and reports the script's distinct wrong-target
   exception. Reusing the original exit would incorrectly suppress it. *)
Definition reuse_roots := case_roots SuppressError.
Definition first_result := demo_run SuppressError.
Definition held_roots := reuse_roots ⊎ {[+ 4 +]}.
Definition first_dead := candidates first_result.2 held_roots.
Definition first_sweep := sweep first_result.2 held_roots.
Definition second_result := manager_run demo_policy (demo_script SuppressError) 4 first_sweep.
Definition second_roots := with_indicator reuse_roots (Some 13).
Definition second_dead := candidates second_result.2 second_roots.
Definition second_sweep := sweep second_result.2 second_roots.

Lemma first_reuses_receiver :
  first_result.1 = Returned Suppressed ∧
  class_field first_sweep (parent_order demo_policy) 4 (method_name ExitMethod) = Some 7 ∧
  dom first_dead = ({[6;15;16]} : gset nat).
Proof.
  split; first by vm_compute. split; first by vm_compute.
  apply (bool_decide_eq_true_1 (dom first_dead = ({[6;15;16]} : gset nat))). by vm_compute.
Qed.

Lemma fresh_second_lookup :
  second_result.1 = Raised 13 ∧ dom second_dead = ({[4;17;18]} : gset nat).
Proof.
  split; first by vm_compute.
  apply (bool_decide_eq_true_1 (dom second_dead = ({[4;17;18]} : gset nat))). by vm_compute.
Qed.

Example collect_between_invocations `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !ghost_varG Σ (option nat)} :
  ⊢ |==> ∃ γ η ρ, root γ 10 ∗
    manager_trace demo_policy (demo_script SuppressError) γ η ρ (Handlers None [])
      second_sweep reuse_roots (Some 13) ∗
    (∀ x, ⌜x ∈ ({[4;6;15;16;17;18]} : gset nat)⌝ -∗ retired γ x).
Proof.
  iMod (start_checked_case SuppressError) as (γ η ρ) "(Ht & Hx & Hw)".
  have Hfirst : pending_error first_result.1 = None by rewrite (proj1 first_reuses_receiver).
  iMod (invoke_twice demo_policy (demo_script SuppressError) γ η ρ _
    (demo_heap SuppressError) reuse_roots 4 Hfirst with "Hx Hw") as "(Hw & #Hfirst & #Hsecond)".
  iEval (fold first_result; fold held_roots; fold first_sweep; fold second_result;
    rewrite (proj1 fresh_second_lookup)) in "Hw".
  iEval (fold first_result; fold held_roots; fold first_sweep; fold second_result;
    rewrite (proj1 fresh_second_lookup)) in "Hsecond".
  iMod (restore_outer_trace with "Hw Ht") as "[Hw Houter]".
  iModIntro. iExists γ, η, ρ. iFrame "Houter Hw". iIntros (x Hx).
  have Hunion : x ∈ dom first_dead ∪ dom second_dead.
  { rewrite (proj2 (proj2 first_reuses_receiver)) (proj2 fresh_second_lookup). set_solver. }
  apply elem_of_union in Hunion as [Hdead|Hdead].
  - by iApply (retired_from_domain γ first_dead x Hdead with "Hfirst").
  - by iApply (retired_from_domain γ second_dead x Hdead with "Hsecond").
Qed.
