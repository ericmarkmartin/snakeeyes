From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result ExceptionStack ContextManager
  ManagerProfile ManagerScript.
From SnakeEyes.Iris Require Import Contract Ownership ExceptionStack ContextManager
  ContextRealization ContextScope ContextFrames ContextHooks ManagerMethods ManagerEdit
  ManagerCalls Realization.

Section Manager.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation extra := (script_extra policy script γ).
  Local Notation state := (script_state policy script γ η ρ).
  Local Notation model := (script_model policy script).
  Local Notation carry := (λ _ : unit, emp%I).
  Local Notation enter := (script_enter_call policy script γ ρ).
  Local Notation leave := (managed_exit model γ η ρ id extra (script_exit_call policy script γ ρ)).
  Local Notation discard := (discard_temporary γ).
  Local Notation execute := (script_body_call script γ ρ).
  Local Notation test := (script_test_call script γ ρ).
  Local Notation finish := (finish_context γ η ρ).
  Local Notation lookup := (lookup_manager policy γ ρ).

  Definition script_manager : binding Σ Id (api_result (completion unit) Id) :=
    manager_entry discard lookup enter execute leave test finish.

  Lemma realize_script_manager : realizable script_manager.
  Proof.
    apply realize_manager; [apply realize_discard|apply realize_lookup_manager|
      apply realize_enter_call|apply realize_body_call|apply realize_managed_exit, realize_exit_call|
      apply realize_test_call|apply realize_finish].
  Qed.

  Lemma script_manager_spec s :
    ⊢ context_spec model (state s) (root γ) (script_body script) carry script_manager.
  Proof.
    iApply (implement_scoped_manager model state (frame_ticket η) (root γ) s discard
      leave test finish carry lookup enter (script_body script) execute with "[] [] [] [] [] [] []").
    - iApply (lookup_manager_spec policy γ η ρ (script_resources script γ)
        (script_enter policy script) (script_exit policy script) (script_test script) s).
    - iApply (implement_discard model γ η ρ id extra s). done.
    - iApply (enter_call_spec policy script γ η ρ s).
    - iApply (body_call_spec policy script γ η ρ s).
    - iApply (implement_managed_exit model γ η ρ id extra _ s).
      iApply (exit_call_spec policy script γ η ρ).
    - iApply (test_call_spec policy script γ η ρ s).
    - iApply (implement_finish model γ η ρ id extra s). done.
  Qed.

  Lemma execute_script_manager s x h :
    root γ x -∗ state s h None ==∗ ∃ out after,
      ⌜with_context model (script_body script) x h out after⌝ ∗
      state s after (pending_error out).
  Proof.
    iIntros "Hx Hw". iPoseProof (script_manager_spec s) as "#H".
    iPoseProof ("H" with "Hx Hw") as "Hrun".
    iMod (realize_script_manager x _ with "Hrun") as (out after Hstep) "[_ Hw]".
    iExists out, after. by iFrame.
  Qed.
End Manager.
