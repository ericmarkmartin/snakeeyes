From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit Floating
  FloatMethods FloatSceneGraph FloatGraph.
From SnakeEyes.Iris Require Import Contract Ownership GraphTransition GraphEdit
  GraphAnswer Publication Loan ScalarLoan ResultLoan FloatMethods FloatProtocol
  GraphScalar FloatIndex Realization.
Require SnakeEyes.Iris.Floating.

Lemma boxed_live w d : live (heap w) (box_id d).
Proof. destruct d; apply constants_live; apply list_elem_of_In; vm_compute; tauto. Qed.
Lemma long_pending w n : available (heap w) (pending (long_reply n)).
Proof.
  destruct n as [[|p|p]|]; last apply type_error_live.
  - by apply constants_live; apply list_elem_of_In; vm_compute; tauto.
  - by apply constants_live; apply list_elem_of_In; vm_compute; tauto.
  - destruct p; [| |done]; apply constants_live; apply list_elem_of_In; vm_compute; tauto.
Qed.

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation handles := (logical_handle hold).
  Local Notation graph_result := (graph_answer γ heap η).
  Local Notation result := (api_result nat nat).

  Local Notation scalar_result := (scalar_answer γ heap η).
  Local Notation raw := (api_result atom nat).
  Local Notation pair := (nat * nat)%type.
  Local Notation alert_entry := (binding Σ pair (api_result unit nat)).
  Local Notation both := (together hold hold).

  Definition fail {A} : binding Σ A raw := scalar_result (λ _ w, (Raised type_error,w)).
  Definition package : binding Σ atom result :=
    graph_result (λ d w, (Returned (box_id d),emit w (Box d))).
  Definition integer_entry := scalar_result (λ x w,
    (long_reply (integer x),emit w (ToDouble (integer x)))).
  Definition install_entry : alert_entry :=
    scalar_result (λ _ w, (warning_reply w,emit w Warning)).

  Lemma fail_ok {A} (borrow : A -> iProp Σ) (select : A -> nat) :
    ⊢ loan_operation current borrow scalar (λ a, reject (bad_input (select a))) fail.
  Proof.
    apply implement_scalar_answer. intros a w. split; first apply SameGraph.
    split; first apply type_error_live. by exists type_error.
  Qed.
  Lemma package_ok warning : ⊢ box_spec (profile warning) current hold package.
  Proof.
    iIntros "!>" (d w) "_ Hw".
    iApply (run_answer γ heap η (λ d w, (Returned (box_id d),emit w (Box d)))
      d w _ (emitted_edit _ _) (boxed_live _ _) with "Hw").
    iIntros "Hw Hout". iExists (emit w (Box d)). iFrame. iPureIntro.
    by apply (boxes warning d w).
  Qed.
  Lemma integer_ok warning :
    ⊢ Iris.Floating.extract_spec (arithmetic (profile warning)) current handles LongValue
      integer_entry.
  Proof.
    rewrite /Iris.Floating.extract_spec scalar_equiv.
    apply implement_scalar_answer. intros x w. split; first apply emitted_edit.
    split; first apply long_pending. split; first done.
    change (match long_reply (integer x) with Returned _ => integer x <> None
      | Raised _ => True end). by destruct (integer x) as [n|]; [destruct (long_reply (Some n))|].
  Qed.
  Lemma install_ok : ⊢ warning_spec (profile ordinary) current hold install_entry.
  Proof.
    apply implement_scalar_answer. intros [x tmp] w. split; first apply emitted_edit.
    split; last done.
    change (available (heap (emit w Warning)) (pending (warning_reply w))).
    unfold warning_reply. destruct (policy w); try done.
    by apply constants_live; apply list_elem_of_In; vm_compute; tauto.
  Qed.

  Definition services (alert : alert_entry) : float_services Σ nat nat atom :=
    Services (dispatch γ η float_name) fail alert (drop γ η) package
      (acquire γ η) integer_entry (retain γ η) fail (unsupported γ η).

  Theorem services_ok warning alert :
    warning_spec (profile warning) current hold alert -∗
    service_spec (profile warning) no_number current hold (services alert).
  Proof.
    iIntros "#Halert !>". iSplit; first iApply dispatch_ok.
    iSplit; first iApply (fail_ok both snd).
    iSplit; first iApply "Halert".
    iSplit; first iApply drop_ok.
    iSplit; first iApply package_ok.
    iSplit; first iApply acquire_ok.
    iSplit; first iApply integer_ok.
    iSplit; first iApply retain_ok.
    iSplit; first iApply (fail_ok hold id).
    iApply unsupported_ok.
  Qed.
  Lemma complete_services alert :
    realizable alert -> complete (services alert).
  Proof.
    intros H. unfold complete. cbn [services invoke wrong warn FloatProtocol.drop
      box get_index read_long FloatProtocol.retain FloatProtocol.fail parser].
    split; first apply dispatch_real.
    split; first apply realize_scalar_answer.
    split; first done.
    split; first apply realize_edit.
    split; first apply realize_answer.
    split; first apply acquire_real.
    split; first apply realize_scalar_answer.
    split; first apply realize_answer.
    split; [apply realize_scalar_answer|apply realize_answer].
  Qed.
End Services.
