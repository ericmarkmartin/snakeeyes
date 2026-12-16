From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit
  Methods CheckedMethod Floating ResultCheck ComplexMethods ComplexGraph.
From SnakeEyes.Iris Require Import Contract Ownership Effects Methods CheckedMethod
  GraphTransition GraphEdit GraphAnswer GraphScalar RootedOperation LengthConversion
  Publication ScalarLoan ResultLoan ResultCheck Realization ComplexMethods.
Require SnakeEyes.Iris.Floating.

Lemma get_live d w after :
  live (heap after) (result_id (get_result d w)).
Proof.
  apply constants_live. unfold get_result.
  destruct (Nat.eqb d original); [destruct (policy w)|]; apply list_elem_of_In; vm_compute; tauto.
Qed.
Lemma call_live f w after :
  live (heap after) (result_id (call_result f w)).
Proof.
  apply constants_live. unfold call_result.
  destruct (Nat.eqb f captured); [destruct (policy w)|]; apply list_elem_of_In; vm_compute; tauto.
Qed.
Lemma warning_pending x w after :
  available (heap after) (pending (warn_result x w)).
Proof.
  unfold warn_result. destruct (bool_decide (resolve w x = Some replacement)).
  - destruct (policy w); try done. apply constants_live, list_elem_of_In. vm_compute. tauto.
  - apply constants_live, list_elem_of_In. vm_compute. tauto.
Qed.
Lemma real_pending x w after :
  available (heap after) (pending (float_result x w)).
Proof.
  unfold float_result. destruct (Nat.eqb x receiver).
  - destruct (policy w); try done. apply constants_live, list_elem_of_In. vm_compute. tauto.
  - apply constants_live, list_elem_of_In. vm_compute. tauto.
Qed.

Section Implementation.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation handles := (logical_handle hold).

  Local Notation object_reply := (graph_answer γ heap η).
  Local Notation scalar_reply := (scalar_answer γ heap η).
  Local Notation check := (checks profile).
  Local Notation input := (nat * nat)%type.
  Local Notation result := (api_result nat nat).
  Local Notation pair := (symbol * symbol)%type.
  Local Notation real := (api_result symbol nat).

  Definition getter d : binding Σ nat result :=
    object_reply (λ _ w, (get_result d w,emit w (Bind d))).
  Definition body : binding Σ nat result :=
    object_reply (λ f w, (call_result f w,emit w (Invoke f))).
  Definition retire (event_of : nat -> option nat -> event) : binding Σ nat unit :=
    edit_step γ heap η (λ x w err, (tt,emit w (event_of x err),err))
      (@Some nat) (λ _, None).
  Definition reject_entry : binding Σ input (api_result pair nat) :=
    scalar_reply (λ a w, (Raised type_error,emit w (Reject a.2))).
  Definition warning : binding Σ input (api_result unit nat) :=
    scalar_reply (λ a w, (warn_result a.1 w,emit w (Warn (resolve w a.1)))).
  Definition fallback : binding Σ nat real :=
    scalar_reply (λ x w, (float_result x w,emit w (AsDouble x))).

  Definition services := Services getter body (retire Unbind) reject_entry warning
    (retire Release) fallback.
  Definition entry imag := access_entry profile current services imag.

  Lemma getter_ok : ⊢ getters calls complex_name current hold getter.
  Proof.
    iIntros "!>" (d) "!>". iIntros (arg x w _) "Hx Hw".
    iApply (run_answer γ heap η (λ _ : nat, λ w, (get_result d w,emit w (Bind d)))
      arg w _ (emitted_edit _ _) (get_live _ _ _) with "Hw").
    iIntros "Hw Hf". iExists (emit w (Bind d)). by iFrame.
  Qed.
  Lemma body_ok : ⊢ rooted_operation current hold (invoke calls) body.
  Proof.
    apply implement_answer. intros f w Hf. split; first apply emitted_edit.
    split; first apply call_live. done.
  Qed.
  Lemma retire_ok event_of :
    ⊢ drop_value_spec current hold (λ x err w after, after = emit w (event_of x err))
      (retire event_of).
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iApply (run_preserving γ heap η (λ x w err, (tt,emit w (event_of x err),err))
      (@Some nat) (λ _, None) x w err _ with "Hw Hx"); [apply emitted_edit|done|done|].
    iIntros "Hw _". iExists (emit w (event_of x err)). by iFrame.
  Qed.
  Lemma wrong_ok : ⊢ invalid_spec check current hold reject_entry.
  Proof.
    apply implement_scalar_answer. intros [x tmp] w. split; first apply emitted_edit.
    split; last by exists type_error. apply constants_live, list_elem_of_In. vm_compute. tauto.
  Qed.
  Lemma warning_entry_ok : ⊢ warning_spec check current hold warning.
  Proof.
    apply implement_scalar_answer. intros [x tmp] w. split; first apply emitted_edit.
    split; last done. apply warning_pending.
  Qed.
  Lemma fallback_ok :
    ⊢ Iris.Floating.extract_spec floating current handles FloatValue fallback.
  Proof.
    rewrite /Iris.Floating.extract_spec scalar_equiv.
    apply implement_scalar_answer. intros x w. split; first apply emitted_edit.
    split; last done. apply real_pending.
  Qed.
  Theorem services_ok : ⊢ service_spec profile current hold services.
  Proof.
    iIntros "!>". iSplit; first iApply getter_ok. iSplit; first iApply body_ok.
    iSplit; first iApply (retire_ok Unbind). iSplit; first iApply wrong_ok.
    iSplit; first iApply warning_entry_ok. iSplit; first iApply (retire_ok Release).
    iApply fallback_ok.
  Qed.
  Lemma services_real : complete services.
  Proof.
    unfold complete. cbn [services get call unbind_target wrong notify drop real_value].
    split.
    { intros d. exact (realize_answer γ heap η
        (λ _ : nat, λ w, (get_result d w,emit w (Bind d)))). }
    split; first exact (realize_answer γ heap η
      (λ f w, (call_result f w,emit w (Invoke f)))).
    split; first exact (realize_edit γ heap η
      (λ x w err, (tt,emit w (Unbind x err),err)) (@Some nat) (λ _, None)).
    split; first exact (realize_scalar_answer γ heap η
      (λ a : input, λ w, (Raised (Value:=pair) type_error,emit w (Reject a.2)))).
    split; first exact (realize_scalar_answer γ heap η
      (λ a : input, λ w, (warn_result a.1 w,emit w (Warn (resolve w a.1))))).
    split; first exact (realize_edit γ heap η
      (λ x w err, (tt,emit w (Release x err),err)) (@Some nat) (λ _, None)).
    exact (realize_scalar_answer γ heap η
      (λ x w, (float_result x w,emit w (AsDouble x)))).
  Qed.
  Theorem public_spec imag : ⊢ access_spec profile current handles imag (entry imag).
  Proof.
    iApply (implement_access profile current hold services imag exact_ok ComplexGraph.warning_ok).
    iApply services_ok.
  Qed.
  Corollary extraction_spec imag :
    ⊢ Iris.Floating.extract_spec (installed profile) current handles (part imag) (entry imag).
  Proof. rewrite -access_spec_equiv. apply public_spec. Qed.
  Lemma public_real imag : realizable (entry imag).
  Proof. exact (realize_access profile current services imag services_real). Qed.
End Implementation.
