From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Attributes ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun ManagerCases CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership ExceptionStack ManagerEdit ManagerSetup.

Section Checks.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat), !ghost_varG Σ (option nat)}.
  Local Notation base := (Handlers (None : option nat) []).
  Local Notation state := (λ c, script_state demo_policy (demo_script c)).
  Local Notation new_exit := (λ c, class_field (demo_run c).2 (parent_order demo_policy)
    4 (method_name ExitMethod)).

  (* Every branch starts with a fresh checked graph and an active
     outer handler. Returning the older exception's root requires the
     original ticket, so each branch must unwind the inner handler. *)
  Lemma run_manager_case c :
    ⊢ |==> ∃ γ η ρ, root γ 10 ∗
      state c γ η ρ base (demo_run c).2 (pending_error (expected_outcome c)) ∗
      ⌜new_exit c = expected_exit_field c⌝.
  Proof.
    have Hcls : is_class (demo_heap c) (bound_class demo_policy).
    { apply check_class_exact. destruct c; vm_compute; reflexivity. }
    have Hlive : Forall (live (demo_heap c))
      (manager_snapshot_roots demo_policy (demo_script c) 10 4).
    { apply check_roots_exact. destruct c; vm_compute; reflexivity. }
    iMod (nested_manager demo_policy (demo_script c) (demo_heap c) 10 4
      (demo_closed c) Hcls (ltac:(done)) Hlive) as (γ η ρ) "[Hs Hw]".
    iMod (restore_enclosing with "Hw Hs") as "[Hw Houter]".
    iModIntro. iExists γ, η, ρ. iFrame "Houter". iSplit; last by iPureIntro; apply demo_exit_updated.
    rewrite -(demo_outcome c). iExact "Hw".
  Qed.

  Example unsuppressed_outer_alias :
    ⊢ |==> ∃ γ η ρ rs, object_store γ (demo_run PropagateError).2 rs ∗
      ⌜3 ≤ multiplicity 10 rs⌝ ∗
      (object_store γ (demo_run PropagateError).2 rs -∗ root γ 10 ∗
        state PropagateError γ η ρ base (demo_run PropagateError).2 (Some 10)).
  Proof.
    iMod (run_manager_case PropagateError) as (γ η ρ) "(Houter & Hw & _)".
    iModIntro. iExists γ, η, ρ.
    iApply (reserved_alias demo_policy (demo_script PropagateError) with "Houter Hw").
    change (10 ∈ [8;9;10;11;13;14]). set_solver.
  Qed.
End Checks.
