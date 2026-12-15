From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle.
From SnakeEyes.Iris Require Import Contract.

Section Lifecycle.
  Context {Σ : gFunctors} {W I O C E V : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable runtime : W -> iProp Σ.
  Variable saved reset : T -> I -> iProp Σ.
  Variable retired : T -> iProp Σ.
  Variable authority : I -> interpreter_phase -> iProp Σ.
  Variable thread_value : option T -> V -> iProp Σ.
  Variable interpreter_value : I -> V -> Prop.
  Implicit Types (current t : T) (i j : I) (w : W).

  (* Creation returns the same saved-state permission accepted by
     ThreadAPI.attach_spec. Clearing exchanges it for deletion authority. *)
  Definition thread_post current i w v : iProp Σ :=
    (∃ out after, ⌜new_thread_step model worker ops current i w out after⌝ ∗
      thread_value out v ∗ runtime after ∗
      match out with None => True | Some t => saved t i end)%I.

  Definition new_thread_spec (entry : binding Σ I V) : iProp Σ :=
    (□ ∀ current i w, ⌜active model worker ops current i w⌝ -∗ runtime w -∗
      run entry i (thread_post current i w))%I.

  Definition clear_thread_spec (entry : binding Σ T unit) : iProp Σ :=
    (□ ∀ current i t w, ⌜spare model worker ops current i t w⌝ -∗ saved t i -∗ runtime w -∗
      run entry t (λ _, ∃ after, ⌜clear_thread_step model worker ops current i t w after⌝ ∗
        reset t i ∗ runtime after))%I.

  Definition delete_thread_spec (entry : binding Σ T unit) : iProp Σ :=
    (□ ∀ current i t w, ⌜cleared_spare model worker ops current i t w⌝ -∗
      reset t i -∗ runtime w -∗
      run entry t (λ _, ∃ after, ⌜delete_thread_step model worker ops current i t w after⌝ ∗
        retired t ∗ runtime after))%I.

  Definition temporary_post current i w created : iProp Σ :=
    (∃ after, ⌜temporary_step model worker ops current i w created after⌝ ∗ runtime after ∗
      if created then ∃ t, ⌜thread_homes (schedule_of model w) !! t = None /\
        thread_homes (schedule_of model after) !! t = Some None⌝ ∗ retired t
      else True)%I.

  Lemma temporary_calls create clear delete current i w :
    active model worker ops current i w ->
    new_thread_spec create -∗ clear_thread_spec clear -∗ delete_thread_spec delete -∗ runtime w -∗
    run create i (λ v, ∃ out, thread_value out v ∗
      match out with
      | None => temporary_post current i w false
      | Some t => run clear t (λ _, run delete t (λ _, temporary_post current i w true))
      end)%I.
  Proof.
    iIntros (Hactive) "#Hcreate #Hclear #Hdelete Hw".
    iApply (run_wand with "(Hcreate [//] Hw)"). iIntros (v) "H".
    iDestruct "H" as (out allocated Hnew) "(Hv & Hw & Ht)".
    iExists out. iFrame "Hv". destruct out as [t|]; last by iExists allocated; iFrame.
    have Hspare := proj2 (proj2 (proj2 Hnew)).
    iApply (run_wand with "(Hclear [//] Ht Hw)"). iIntros (u) "H".
    iDestruct "H" as (cleaned Hclear) "[Ht Hw]". have Hreset := proj2 Hclear.
    iApply (run_wand with "(Hdelete [//] Ht Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hdelete) "[Ht Hw]".
    iExists after. iFrame "Hw". iSplit.
    - iPureIntro. by exists t, allocated, cleaned.
    - iExists t. iFrame. iPureIntro. split; first exact (proj1 (proj2 Hnew)).
      exact (proj1 (deleted_state _ _ _ _ _ _ _ _ Hdelete)).
  Qed.

  Definition new_interpreter_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ current i w, ⌜may_create model worker ops current i w⌝ -∗ runtime w -∗
      run entry tt (λ v, ∃ j after, ⌜new_interpreter_step model worker ops current i w j after⌝ ∗
        ⌜interpreter_value j v⌝ ∗ authority j RawInterpreter ∗ runtime after))%I.

  Definition clear_interpreter_spec (entry : binding Σ I unit) : iProp Σ :=
    (□ ∀ current i j w, ⌜may_clear model worker ops current i j w⌝ -∗
      authority j ReadyInterpreter -∗ runtime w -∗
      run entry j (λ _, ∃ after, ⌜clear_interpreter_step model worker ops current i j w after⌝ ∗
        authority j ClearedInterpreter ∗ runtime after))%I.

  Definition delete_interpreter_spec (entry : binding Σ I unit) : iProp Σ :=
    (□ ∀ current i j w, ⌜cleared_target model worker ops current i j w⌝ -∗
      authority j ClearedInterpreter -∗ runtime w -∗
      run entry j (λ _, ∃ after, ⌜delete_interpreter_step model worker ops current i j w after⌝ ∗
        authority j RetiredInterpreter ∗ runtime after))%I.

  Lemma teardown_calls clear delete current i j w :
    may_clear model worker ops current i j w ->
    clear_interpreter_spec clear -∗ delete_interpreter_spec delete -∗
    authority j ReadyInterpreter -∗ runtime w -∗
    run clear j (λ _, run delete j (λ _, ∃ cleaned after,
      ⌜clear_interpreter_step model worker ops current i j w cleaned⌝ ∗
      ⌜delete_interpreter_step model worker ops current i j cleaned after⌝ ∗
      authority j RetiredInterpreter ∗ runtime after))%I.
  Proof.
    iIntros (Hcan) "#Hclear #Hdelete Hj Hw".
    iApply (run_wand with "(Hclear [//] Hj Hw)"). iIntros (u) "H".
    iDestruct "H" as (cleaned Hclear) "[Hj Hw]". have Hreset := proj2 Hclear.
    iApply (run_wand with "(Hdelete [//] Hj Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hdelete) "[Hj Hw]". iExists cleaned, after. by iFrame.
  Qed.
End Lifecycle.
