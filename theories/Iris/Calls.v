From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls.
From SnakeEyes.Iris Require Import Contract.

Section Calls.
  Context {Σ : gFunctors} {W O H E : Type}.
  Variable model : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition generic_noargs_spec (entry : binding Σ H result) : iProp Σ :=
    unary_spec runtime receiver (λ x, apply_call model x None None) entry.

  (* The callback may change the world. Only a proof of the selected
     route determines a particular return value and final world. *)
  Lemma run_known_callback entry p x w route value final :
    dispatch model w x = route ->
    (forall out after, invoke model route x None None w out after ->
       out = Returned value /\ after = final) ->
    generic_noargs_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned value⌝ ∗ receiver p x ∗ runtime final None)%I.
  Proof.
    iIntros (Hroute Hknown) "Hapi Hp Hw".
    iApply (run_unary_known runtime receiver _ entry p x w (Returned value) final with "Hapi Hp Hw").
    intros out after [Hinvoke _]. rewrite Hroute in Hinvoke. by apply Hknown.
  Qed.

  Lemma run_not_callable entry p x w :
    dispatch model w x = NotCallable ->
    generic_noargs_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, receiver p x ∗ ∃ e after, ⌜out = Raised e⌝ ∗
       ⌜invoke model NotCallable x None None w out after⌝ ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hroute) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw".
    destruct (no_call_slot _ _ _ _ _ _ _ Hroute Hcall) as [e ->].
    destruct Hcall as [Hinvoke _]. rewrite Hroute in Hinvoke.
    iFrame "Hp". iExists e, after. by iFrame.
  Qed.

  (* Tuple/dictionary validity is checked in the world of the call.
     The returned handles still belong to the caller. Their contents
     can change during the invocation. *)
  Variable argument : H -> option O -> iProp Σ.

  Definition callback_post x args kwargs w out : iProp Σ :=
    (∃ after, ⌜apply_call model x args kwargs w out after⌝ ∗
       runtime after (pending_error out))%I.

  Definition generic_args_spec (entry : binding Σ (H * H) result) : iProp Σ :=
    (□ ∀ p q x args w, ⌜optional_input (tuple_args model w) args⌝ -∗
       receiver p x -∗ argument q args -∗ runtime w None -∗
       run entry (p, q) (λ out, receiver p x ∗ argument q args ∗
         callback_post x args None w out))%I.

  Definition generic_kwargs_spec (entry : binding Σ (H * H * H) result) : iProp Σ :=
    (□ ∀ p q r x args kwargs w, ⌜tuple_args model w args⌝ -∗
       ⌜optional_input (dict_args model w) kwargs⌝ -∗
       receiver p x -∗ receiver q args -∗ argument r kwargs -∗ runtime w None -∗
       run entry (p, q, r) (λ out, receiver p x ∗ receiver q args ∗ argument r kwargs ∗
         callback_post x (Some args) kwargs w out))%I.

  Definition type_action x w (out : result) after :=
    is_type model w (actual_type model w x) /\ out = Returned (actual_type model w x) /\ after = w.

  Definition generic_type_spec (entry : binding Σ H result) : iProp Σ :=
    unary_spec runtime receiver type_action entry.

  Lemma run_actual_type entry p x w :
    generic_type_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, receiver p x ∗ ⌜is_type model w (actual_type model w x)⌝ ∗
      ⌜out = Returned (actual_type model w x)⌝ ∗ runtime w None)%I.
  Proof.
    iIntros "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw". destruct Hcall as [Htype [-> ->]]. by iFrame.
  Qed.
End Calls.
