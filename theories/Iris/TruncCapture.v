From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects GraphEdit
  Methods MethodIndex Integral IndexedInteger IndexedResult Conversion IntegralMethods
  TruncMethod NumberLong TruncGraph TruncCapture.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods
  GraphTransition GraphEdit GraphAnswer RootedOperation RootedTest StorageRead
  LengthConversion MethodIndex IndexedResult IntegralMethods Consumption
  Realization RealizeEffects.
From SnakeEyes.Iris Require Import MethodComparison MethodInvocation MethodProbe
  TruncMethod NumberLong TruncServices.

Section Capture.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation borrowed := (rooted_operation current hold).
  Local Notation answer := (graph_answer γ heap η).
  Local Notation step := (edit_step γ heap η).
  Local Notation ignore := (λ _, @None nat).
  Local Notation target := (method_target nat).
  Local Notation result := (api_result nat nat).
  Local Notation test := (feature_test γ η).

  (* LookupSpecial has already bound the descriptor. Its independent
     root must survive replacement of the class attribute. *)
  Definition loan (t : target) : iProp Σ :=
    (⌜leading_argument t = None⌝ ∗ hold (method_function t))%I.

  Definition read := storage_read current (λ w x, Some (lookup_trunc w x)).
  Definition getter d : binding Σ nat result :=
    answer (λ _ w, (bind_result w d,emit w (Bind d))).
  Definition warn : binding Σ target (api_result unit nat) :=
    step (λ _ w _, (warning_result w,emit w Warning,pending (warning_result w))) ignore ignore.
  Definition invoke : binding Σ target result :=
    answer (λ t w, let f := method_function t in (call_result w f,emit w (Invoke f))).
  Definition release_target : binding Σ target unit :=
    step (λ t w err, (tt,unbind (method_function t) err w,err))
      (λ t, Some (method_function t)) ignore.
  Definition delegate :=
    other_entry warn invoke release_target (finish γ η) (fail γ η) read getter.
  Definition entry :=
    long_entry (test ExactInt) (test HasInt) (test HasIndex)
      (retain γ η) (fail γ η) (index_call γ η) delegate.

  Lemma read_ok : ⊢ special_read_spec methods current hold trunc_name read.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". by iFrame.
  Qed.

  Lemma getter_ok d :
    ⊢ getter_spec methods current (logical_receiver hold) hold trunc_name d (getter d).
  Proof.
    iIntros "!>" (a x w Hselected) "Ha Hw".
    iApply (run_answer γ heap η (λ _ : nat, λ w, (bind_result w d,emit w (Bind d)))
      a w _ with "Hw").
    - apply emitted_edit.
    - apply constants_live. unfold bind_result.
      destruct (Nat.eqb d original), (policy w); apply list_elem_of_In; vm_compute; tauto.
    - iIntros "Hw Hres". iExists (emit w (Bind d)). by iFrame.
  Qed.

  Lemma warn_ok : ⊢ trunc_warning_spec warning current loan warn.
  Proof.
    iIntros "!>" (t w) "Ht Hw".
    iApply (run_edit γ heap η
      (λ _ : target, λ w _, (warning_result w,emit w Warning,pending (warning_result w)))
      ignore ignore t w None _ with "Hw []"); [apply emitted_edit| |done|done|].
    - change (available (heap (emit w Warning)) (pending (warning_result w))).
      unfold warning_result. destruct (policy w); try done.
      apply constants_live, list_elem_of_In. vm_compute. tauto.
    - iIntros "Hw _". iExists (emit w Warning). by iFrame.
  Qed.

  Lemma invoke_ok : ⊢ target_call_spec methods current hold loan [] invoke.
  Proof.
    iIntros "!>" ([f [x|]] w) "[%Hlead Hf] _ Hw"; first discriminate.
    iApply (run_answer γ heap η
      (λ t w, let y := method_function t in (call_result w y,emit w (Invoke y)))
      (Target f None) w _ with "Hw").
    - apply emitted_edit.
    - apply constants_live. change (result_id (call_result w f) ∈ constant_objects).
      unfold call_result. destruct (Nat.eqb f captured), (policy w);
        apply list_elem_of_In; vm_compute; tauto.
    - iIntros "Hw Hres". iExists (emit w (Invoke f)). iFrame. iSplit; first done. by iSplit.
  Qed.

  Lemma release_ok : ⊢ target_drop_spec methods current loan release_target.
  Proof.
    iIntros "!>" ([f [x|]] err w) "[%Hlead Hf] Hw"; first discriminate.
    iApply (run_preserving γ heap η
      (λ t w err, (tt,unbind (method_function t) err w,err))
      (λ t, Some (method_function t)) ignore (Target f None) w err _ with "Hw Hf");
      [|done|done|].
    - change (graph_edit (heap w) (heap (unbind f err w))). unfold unbind.
      destruct (Nat.eqb f captured); [apply emitted_edit|apply SameGraph].
    - iIntros "Hw _". iExists (unbind f err w). by iFrame.
  Qed.

  Theorem delegate_ok : ⊢ borrowed other delegate.
  Proof.
    iApply (implement_other methods profile warning failure current hold loan read getter
      warn invoke release_target (finish γ η) (fail γ η)).
    - iApply read_ok.
    - iIntros "!>" (d). iApply getter_ok.
    - iIntros "!>" (f) "Hf". by iFrame.
    - iApply warn_ok.
    - iApply invoke_ok.
    - iApply release_ok.
    - iApply finish_ok.
    - iApply fail_ok.
  Qed.

  Theorem entry_ok : ⊢ borrowed convert entry.
  Proof.
    iApply (implement_long profile current hold (test ExactInt) (test HasInt) (test HasIndex)
      (retain γ η) (fail γ η) (index_call γ η) delegate other).
    - iApply (inspect_ok current hold (λ w x, features w x ExactInt)).
    - iApply (inspect_ok current hold (λ w x, features w x HasInt)).
    - iApply (inspect_ok current hold (λ w x, features w x HasIndex)).
    - iApply retain_ok.
    - iApply int_ok.
    - iApply index_ok.
    - iApply delegate_ok.
  Qed.

  Lemma realize_delegate : realizable delegate.
  Proof.
    apply realize_other.
    - apply realize_storage_read.
    - intros d. exact (realize_answer γ heap η (λ _ : nat, λ w,
        (bind_result w d,emit w (Bind d)))).
    - exact (realize_edit γ heap η
        (λ _ : target, λ w _, (warning_result w,emit w Warning,pending (warning_result w)))
        ignore ignore).
    - exact (realize_answer γ heap η
        (λ t w, let f := method_function t in (call_result w f,emit w (Invoke f)))).
    - exact (realize_edit γ heap η
        (λ t w err, (tt,unbind (method_function t) err w,err))
        (λ t, Some (method_function t)) ignore).
    - exact (realize_finish γ η).
    - unfold fail. apply realize_answer.
  Qed.

  Theorem realize_entry : realizable entry.
  Proof.
    apply realize_long.
    - exact (realize_inspect current (λ w x, features w x ExactInt)).
    - exact (realize_inspect current (λ w x, features w x HasInt)).
    - exact (realize_inspect current (λ w x, features w x HasIndex)).
    - unfold retain. apply realize_answer.
    - unfold fail. apply realize_answer.
    - unfold index_call. apply realize_answer.
    - apply realize_delegate.
  Qed.
End Capture.
