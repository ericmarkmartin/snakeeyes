From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace ManagerSweep ManagerSnapshot.
From SnakeEyes.Runtime Require Import Attributes ManagerCases CheckGraph.

Definition case_roots c := manager_roots demo_policy (demo_script c) 10.
Definition case_pending c := pending_error (expected_outcome c).
Definition case_retirements c :=
  candidates (demo_run c).2 (with_indicator (case_roots c) (case_pending c)).
Definition swept_case c :=
  sweep (demo_run c).2 (with_indicator (case_roots c) (case_pending c)).

(* 15 and 16 are the fresh wrapper identities. Missing methods affect
   how many wrappers were allocated. A direct exit has no wrapper. *)
Definition retired_ids c : gset nat :=
  match c with
  | NoEnter => {[4;5]}
  | NoExit | DirectExit => {[4;6;15]}
  | EnterRaises => {[4;15;16]}
  | _ => {[4;6;15;16]}
  end.

Lemma retired_exact c : dom (case_retirements c) = retired_ids c.
Proof. apply (bool_decide_eq_true_1 (dom (case_retirements c) = retired_ids c)). destruct c; vm_compute; reflexivity. Qed.

Lemma class_update_survives c :
  field_at (swept_case c) 3 (method_name ExitMethod) = expected_exit_field c.
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma case_exception_count c :
  multiplicity 10 (with_indicator (case_roots c) (case_pending c)) =
    match c with PropagateError => 3 | _ => 2 end.
Proof. destruct c; vm_compute; reflexivity. Qed.

Section Collection.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat), !ghost_varG Σ (option nat)}.
  Local Notation base := (Handlers (None : option nat) []).
  Local Notation active := (push_frame (Some 10) base).
  Local Notation trace := (λ c, manager_trace demo_policy (demo_script c)).

  Lemma start_checked_case c :
    ⊢ |==> ∃ γ η ρ, frame_ticket η base ∗ root γ 4 ∗
      trace c γ η ρ active (demo_heap c) (case_roots c ⊎ {[+ 4 +]}) None.
  Proof.
    have Hcls : is_class (demo_heap c) (bound_class demo_policy).
    { apply check_class_exact. destruct c; vm_compute; reflexivity. }
    have Hlive : Forall (live (demo_heap c))
      (manager_snapshot_roots demo_policy (demo_script c) 10 4).
    { apply check_roots_exact. destruct c; vm_compute; reflexivity. }
    exact (start_manager_trace demo_policy (demo_script c) (demo_heap c) 10 4
      (demo_closed c) Hcls (ltac:(done)) Hlive).
  Qed.

  Lemma retired_from_domain γ group x :
    x ∈ dom group -> retired_facts γ group -∗ retired γ (x : nat).
  Proof.
    rewrite elem_of_dom. iIntros ([d Hd]) "H". by iApply (retired_member _ _ _ _ Hd with "H").
  Qed.

  Lemma collect_manager_case c :
    ⊢ |==> ∃ γ η ρ, root γ 10 ∗ trace c γ η ρ base (swept_case c) (case_roots c)
      (case_pending c) ∗ (∀ x, ⌜x ∈ retired_ids c⌝ -∗ retired γ x).
  Proof.
    iMod (start_checked_case c) as (γ η ρ) "(Ht & Hx & Hw)".
    iMod (execute_and_sweep demo_policy (demo_script c) γ η ρ active (demo_heap c)
      (case_roots c) 4 with "Hx Hw") as "[Hw #Hdead]".
    iEval (fold (demo_run c); rewrite (demo_outcome c)) in "Hw".
    iEval (fold (demo_run c); rewrite (demo_outcome c)) in "Hdead".
    iMod (restore_outer_trace with "Hw Ht") as "[Hw Houter]".
    iModIntro. iExists γ, η, ρ. iFrame "Houter Hw".
    iIntros (x Hx). iApply (retired_from_domain γ (case_retirements c) x with "Hdead").
    by rewrite retired_exact.
  Qed.
End Collection.
