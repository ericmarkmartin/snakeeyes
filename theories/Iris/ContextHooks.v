From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership ContextManager ContextScope
  ContextFrames ExceptionStack StorageRead Loan Realization.

(* The exit callback can use the visible exception, including through
   further nested handlers. The saved ticket stays in the caller. *)
Definition exit_ready {Id} (s : handler_stack Id) (args : exit_arguments Id Id) :=
  match args with
  | NoException => True
  | Handling e _ _ _ => local_handler s = Some e ∧ visible_handler s = Some e
  end.

Section Hooks.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Context {W Slot A : Type}.
  Variable model : context_model W Id Slot Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation state := (manager_state γ η ρ heap extra).
  Local Notation ticket := (frame_ticket η).
  Local Notation reason := (api_result A Id).
  Local Notation result := (api_result Id Id).

  (* A reader may hold a stronger private representation. Keep it
     intact while extracting arguments from its public view. *)
  Definition exit_store w (index : handler_stack Id * option Id * iProp Σ) :=
    (index.2 ∗ □ (index.2 -∗ state index.1.1 w index.1.2))%I.
  Definition exit_input w (a : Id * reason) := Some (a.1,exit_args model w a.2).

  Variable callback : binding Σ (Id * exit_arguments Id Id) result.

  Definition exit_hook_spec : iProp Σ :=
    (□ ∀ s f args w, ⌜exit_ready s args⌝ -∗ root γ f -∗ state s w None -∗
      run callback (f,args) (λ reply, ∃ after,
        ⌜invoke_exit model f args w reply after⌝ ∗ root γ f ∗
        returned_ref (root γ) reply ∗ state s after (pending_error reply)))%I.

  Definition exit_with_args := loan_binding (storage_read exit_store exit_input) callback.

  Definition managed_exit : binding Σ (Id * reason) result.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | Returned _ => run exit_with_args a Φ
      | Raised e => run (begin_handler γ η ρ) e (λ _, run exit_with_args a Φ)
      end |}.
    iIntros ([f [v|e]] Φ Ψ) "H Hk"; first by iApply (run_wand exit_with_args with "H Hk").
    iApply (run_wand (begin_handler γ η ρ) with "H"). iIntros (_) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_managed_exit :
    realizable callback -> realizable managed_exit.
  Proof.
    intros Hcall.
    have Hargs : realizable exit_with_args
      by apply realize_loan; [apply realize_storage_read|done].
    iIntros ([f [a|e]] Φ) "H"; first by iApply (Hargs (f,Returned a)).
    iMod (realize_begin_handler γ η ρ e _ with "H") as (_) "H".
    by iApply (Hargs (f,Raised e)).
  Qed.

  Lemma run_exit_args s f (r : reason) w :
    exit_hook_spec -∗ root γ f -∗ state (exit_stack s r) w None -∗
    run exit_with_args (f,r) (λ reply, ∃ after,
      ⌜invoke_exit model f (exit_args model w r) w reply after⌝ ∗
      root γ f ∗ returned_ref (root γ) reply ∗
      state (exit_stack s r) after (pending_error reply))%I.
  Proof.
    iIntros "#Hcallback Hf Hw".
    iApply (run_storage_read exit_store exit_input w
      (exit_stack s r,None,state (exit_stack s r) w None) (f,r)
      (f,exit_args model w r) _ eq_refl with "[Hw]").
    { iFrame "Hw". by iIntros "!> $". }
    iIntros "[Hw _]". iApply ("Hcallback" with "[] Hf Hw"). by destruct r.
  Qed.

  Lemma implement_managed_exit s :
    exit_hook_spec -∗ scoped_exit_spec model state ticket (root γ) s managed_exit.
  Proof.
    iIntros "#Hcall !>" (f [a|e] w) "Hf Hw".
    - iPoseProof (run_exit_args s f (Returned a) w with "Hcall Hf Hw") as "H".
      iApply (run_wand exit_with_args with "H"). iIntros (r) "H".
      iDestruct "H" as (after Hstep) "(Hf & Hr & Hw)". iExists after. by iFrame.
    - iPoseProof (run_begin_handler γ η ρ heap extra s w e with "Hw") as "H".
      iApply (run_wand (begin_handler γ η ρ) with "H"). iIntros (_) "[Ht Hw]".
      iPoseProof (run_exit_args s f (Raised e) w with "Hcall Hf Hw") as "H".
      iApply (run_wand exit_with_args with "H"). iIntros (r) "H".
      iDestruct "H" as (after Hstep) "(Hf & Hr & Hw)". iExists after. by iFrame.
  Qed.

  Lemma implement_discard s :
    (∀ f err w, drop_temporary model f err w w) ->
    ⊢ discard_spec model (state s) (root γ) (discard_temporary γ).
  Proof.
    intros Hrelease. iIntros "!>" (f err w) "Hf Hw".
    iPoseProof (run_temporary γ η ρ heap extra s w err f with "Hf Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". iExists w. iFrame. by iPureIntro.
  Qed.

  Lemma implement_finish s :
    (∀ f e err w, finish_handling model f e err w w) ->
    ⊢ scoped_finish_spec (A := A) model state ticket (root γ) s (finish_context γ η ρ).
  Proof.
    intros Hfinish. iIntros "!>" (f e v w) "Hf Hticket Hw".
    iPoseProof (run_temporary γ η ρ heap extra _ w _ f with "Hf Hw") as "H".
    iApply (run_wand (discard_temporary γ) with "H"). iIntros (_) "Hw".
    iPoseProof (run_restore_handler γ η ρ heap extra s w e v with "Hticket Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". iExists w.
    iSplit; first by iPureIntro. by destruct v as [[]|].
  Qed.
End Hooks.
