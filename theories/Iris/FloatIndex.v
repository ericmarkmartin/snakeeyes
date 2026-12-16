From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects GraphEdit
  Methods DirectMethod MethodIndex Integral IndexedInteger FloatSceneGraph FloatGraph.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods
  GraphTransition GraphEdit GraphAnswer RootedOperation StorageRead DirectMethod
  LengthConversion MethodIndex RealizeMethodIndex Realization RealizeEffects.
Require SnakeEyes.Iris.WithIterator.

Lemma answer_live f x w after : live (heap after) (result_id (reply f x w)).
Proof.
  apply constants_live. unfold reply.
  destruct (Nat.eqb f original).
  - destruct (policy w); apply list_elem_of_In; vm_compute; tauto.
  - destruct (Nat.eqb f replacement).
    + destruct (policy w); apply list_elem_of_In; vm_compute; tauto.
    + destruct (Nat.eqb f by_index), (Nat.eqb x small);
        apply list_elem_of_In; vm_compute; tauto.
Qed.
Lemma type_error_live w : live (heap w) type_error.
Proof. by apply constants_live; apply list_elem_of_In; vm_compute; tauto. Qed.

Section Methods.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation operation := (rooted_operation current hold).
  Local Notation graph_result := (graph_answer γ heap η).
  Local Notation step := (edit_step γ heap η).
  Local Notation ignore := (λ _, @None nat).
  Local Notation result := (api_result nat nat).

  Definition primitive f := graph_result (λ x w, (reply f x w,emit w (Invoke f x))).
  Definition unsupported : binding Σ nat result := graph_result (λ _ w, (Raised type_error,w)).
  Definition dispatch key := function_entry methods key current primitive unsupported.

  Lemma unsupported_ok : ⊢ operation no_number unsupported.
  Proof.
    apply implement_answer. intros x w Hx. split; first apply SameGraph.
    split; first apply type_error_live. by exists type_error.
  Qed.
  Lemma primitive_ok key : ⊢ body_spec methods key current hold primitive.
  Proof.
    iIntros "!>" (f x w _) "Hx Hw".
    iApply (run_answer γ heap η (λ x w, (reply f x w,emit w (Invoke f x))) x w _
      (emitted_edit _ _) (answer_live _ _ _ _) with "Hw").
    iIntros "Hw Hout". iExists (emit w (Invoke f x)). by iFrame.
  Qed.
  Lemma dispatch_ok key : ⊢ operation (special_call methods key bad_input []) (dispatch key).
  Proof.
    iApply (implement_direct methods key bad_input current hold primitive unsupported (direct key)).
    - iApply primitive_ok.
    - iApply unsupported_ok.
  Qed.
  Lemma dispatch_real key : realizable (dispatch key).
  Proof.
    exact (realize_direct methods key current primitive unsupported
      (λ f, realize_answer γ heap η (λ x w, (reply f x w,emit w (Invoke f x))))
      (realize_answer γ heap η (λ _ : nat, λ w, (Raised type_error,w)))).
  Qed.

  Definition retain : binding Σ nat result := graph_result (λ x w, (Returned x,w)).
  Definition drop : binding Σ nat unit :=
    step (λ x w err, (tt,emit w (Release x err),err)) (@Some nat) ignore.
  Lemma retain_ok : ⊢ operation succeed retain.
  Proof. apply implement_answer. intros x w Hx. split; [apply SameGraph|done]. Qed.
  Lemma drop_ok : ⊢ drop_value_spec current hold release_value drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iApply (run_preserving γ heap η (λ x w err, (tt,emit w (Release x err),err))
      (@Some nat) ignore x w err _ with "Hw Hx"); [apply emitted_edit|done|done|].
    iIntros "Hw _". iExists (emit w (Release x err)). by iFrame.
  Qed.

  Definition view := storage_read current (λ _ x, Some
    (match integer x with Some n => ExactValue n | None => NotInteger end)).
  Definition clone : binding Σ nat unit :=
    dependent_binding (λ x, step (λ _ w err, (tt,w,err)) ignore (λ _, Some x)).
  Definition index_reject : binding Σ nat (api_result (nat * Z) nat) :=
    step (λ _ w _, (Raised type_error,w,Some type_error)) ignore ignore.
  Definition index_warning : binding Σ nat (api_result unit nat) := pure_binding (λ _, tt).
  Definition acquire := acquire_binding view clone (dispatch index_name)
    (validate_binding view index_reject index_warning drop).

  Lemma view_ok : ⊢ integer_view_spec current hold protocol view.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". iFrame. iPureIntro.
    destruct (integer x) as [n|] eqn:Hx; last exact Hx.
    split; first exact Hx. by exists n.
  Qed.
  Lemma clone_ok : ⊢ index_retain_spec protocol current hold clone.
  Proof.
    iIntros "!>" (x w n _) "Hx Hw". iDestruct (edit_root with "Hw Hx") as %Hlive.
    iApply (run_edit γ heap η (λ _ w err, (tt,w,err)) ignore (λ _, Some x) x w None _
      with "Hw []"); [apply SameGraph|done|exact Hlive|done|].
    iIntros "Hw Href". by iFrame.
  Qed.
  Lemma index_reject_ok : ⊢ invalid_index_spec current hold protocol index_reject.
  Proof.
    iIntros "!>" (x w _) "Hx Hw".
    iApply (run_edit with "Hw []"); [apply SameGraph|apply type_error_live|done|done|].
    iIntros "Hw _". iExists w. iFrame. iPureIntro. by exists type_error.
  Qed.
  Lemma index_warning_ok : ⊢ index_warning_spec current hold protocol index_warning.
  Proof.
    iIntros "!>" (x w n [Hn Hstrict]) "Hx Hw". exfalso. apply Hstrict. by exists n.
  Qed.
  Lemma acquire_ok : ⊢ acquire_index_spec current hold (index engine) acquire.
  Proof.
    iApply (implement_method_index methods protocol current hold).
    - iApply view_ok.
    - iApply clone_ok.
    - iPoseProof (dispatch_ok index_name) as "#Hcall". iIntros "!>" (x w _) "Hx Hw".
      by iApply ("Hcall" with "Hx Hw").
    - iApply implement_validation.
      + iApply view_ok.
      + iApply index_reject_ok.
      + iApply index_warning_ok.
      + iApply drop_ok.
  Qed.
  Lemma acquire_real : realizable acquire.
  Proof.
    apply realize_acquire_index.
    - apply realize_storage_read.
    - unfold clone. apply WithIterator.realize_dependent. intros x. apply realize_edit.
    - apply dispatch_real.
    - apply realize_validate_index; [apply realize_storage_read|apply realize_edit|
        apply realize_pure|apply realize_edit].
  Qed.
End Methods.
