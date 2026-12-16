From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects GraphEdit
  Methods MethodIndex Integral IndexedInteger IndexedResult Conversion IntegralMethods
  TruncMethod NumberLong TruncGraph TruncCapture.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods
  GraphTransition GraphEdit GraphAnswer RootedOperation RootedTest StorageRead
  LengthConversion MethodIndex IndexedResult IntegralMethods Consumption
  Realization RealizeEffects.

Lemma known_reply w x :
  live (heap w) x ->
  let r := index_reply w x in
  graph_edit (heap w) (heap r.2) /\ live (heap r.2) (result_id r.1).
Proof.
  intros Hx. unfold index_reply, slot_reply. destruct (integer x).
  - split; [apply SameGraph|done].
  - destruct (lookup_index w x).
    + split; first apply emitted_edit.
      apply constants_live. unfold index_result. destruct (policy w); apply list_elem_of_In; vm_compute; tauto.
    + split; [apply SameGraph|apply constants_live; apply list_elem_of_In; vm_compute; tauto].
Qed.

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation borrowed := (rooted_operation current hold).
  Local Notation proto := (int_validation profile).
  Local Notation answer := (graph_answer γ heap η).
  Local Notation step := (edit_step γ heap η).
  Local Notation ignore := (λ _, @None nat).
  Local Notation result := (api_result nat nat).

  Definition retain : binding Σ nat result := answer (λ x w, (Returned x,w)).
  Definition fail : binding Σ nat result := answer (λ _ w, (Raised type_error,w)).
  Definition index_call := answer (λ x w, index_reply w x).
  Definition view := storage_read current (λ _ x, Some
    (match payload x with Some n => ExactValue n | None => NotInteger end)).
  Definition feature_test f := inspect current (λ w x, features w x f).
  Definition exact := feature_test ExactInt.
  Definition enabled := feature_test HasIndex.
  Definition copy : binding Σ (nat * Z) result := reindex_binding fail fst.
  Definition drop : binding Σ nat unit :=
    step (λ x w err, (tt,emit w (Release x err),err)) (@Some nat) ignore.
  Definition finish := trunc_result_entry view exact enabled copy drop index_call fail.

  Lemma retain_ok : ⊢ borrowed succeed retain.
  Proof.
    apply implement_answer. intros x w Hx. split; [apply SameGraph|done].
  Qed.
  Lemma fail_ok : ⊢ borrowed failure fail.
  Proof.
    apply implement_answer. intros x w Hx. split; first apply SameGraph.
    split; first by apply constants_live; apply list_elem_of_In; vm_compute; tauto.
    by exists type_error.
  Qed.
  Lemma int_ok : ⊢ borrowed (int_method profile) fail.
  Proof.
    apply implement_answer. intros x w Hx. split; first apply SameGraph.
    split; first by apply constants_live; apply list_elem_of_In; vm_compute; tauto.
    by apply int_failure.
  Qed.
  Lemma index_ok : ⊢ borrowed (public_index engine) index_call.
  Proof.
    apply implement_answer. intros x w Hx. destruct (known_reply w x Hx) as [Hg Hlive].
    split; first done. split; first done. by apply index_exact.
  Qed.

  Lemma view_ok : ⊢ integer_view_spec current hold proto view.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". iFrame. iPureIntro.
    destruct (payload x) as [n|] eqn:Hx; last exact Hx.
    split; first exact Hx. by exists n.
  Qed.
  Lemma exact_ok : ⊢ probe_spec engine current hold exact.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". iFrame. iPureIntro. apply bool_decide_eq_true.
  Qed.
  Lemma copy_ok : ⊢ copy_spec engine current hold copy.
  Proof.
    iIntros "!>" ([x n] w Hn Hstrict) "Hx Hw".
    exfalso. apply Hstrict. by exists n.
  Qed.
  Lemma drop_ok : ⊢ drop_value_spec current hold release_value drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iApply (run_preserving γ heap η (λ x w err, (tt,emit w (Release x err),err))
      (@Some nat) ignore x w err _ with "Hw Hx"); [apply emitted_edit|done|done|].
    iIntros "Hw _". iExists (emit w (Release x err)). by iFrame.
  Qed.
  Lemma finish_ok : ⊢ consuming current hold hold (truncated profile) finish.
  Proof.
    iApply (implement_trunc_result profile current hold view exact enabled copy drop index_call fail).
    - iApply view_ok.
    - iApply exact_ok.
    - iApply inspect_ok.
    - iApply copy_ok.
    - iApply drop_ok.
    - iApply index_ok.
    - iApply fail_ok.
  Qed.
  Lemma realize_finish : realizable finish.
  Proof.
    apply realize_trunc_result.
    - apply realize_storage_read.
    - exact (realize_inspect current (λ w x, features w x ExactInt)).
    - exact (realize_inspect current (λ w x, features w x HasIndex)).
    - apply realize_reindex, realize_answer.
    - apply realize_edit.
    - apply realize_answer.
    - apply realize_answer.
  Qed.
End Services.
