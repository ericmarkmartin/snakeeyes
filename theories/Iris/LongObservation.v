From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph Result Effects EffectTrace
  Integral IntegerWidths MethodIndex IndexedInteger LongOrder LongObservation.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing GraphBootstrap GraphTransition
  Realization StorageRead Methods Publication LengthConversion MethodIndex LongOrder RealizeMethodIndex.
Require SnakeEyes.Iris.HashInteger.

Definition issue (out : api_result nat nat) :=
  match out with Returned obj => Some obj | Raised _ => None end.

(* Each transition changes the history and updates both the temporary
   roots and the indicator of the same authoritative object graph. The
   graph reserves identities, so releasing a root need not retire it. *)
Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable n : Z.
  Variable promote : bool.
  Local Notation hold := (root γ).
  Local Notation current := (state (W:=history) γ pool η).
  Local Notation proto := (protocol n promote).
  Local Notation step := (transition (W:=history) γ pool η).
  Local Notation ignore := (λ _, @None nat).

  Definition inspect := storage_read current (λ _ x,
    Some (if Nat.eqb x temporary then SubclassValue n else NotInteger)).

  Definition retain : binding Σ nat unit :=
    step (λ _ w err, (tt,w,err)) ignore (λ _, Some temporary).

  Definition invoke : binding Σ nat (api_result nat nat) :=
    step (λ x w _, let r := answer x w in (r.1,r.2,pending r.1)) ignore issue.

  Definition fail : binding Σ nat (api_result (nat * Z) nat) :=
    step (λ _ w _, (Raised type_error_id,w,Some type_error_id)) ignore ignore.

  Definition warn : binding Σ nat (api_result unit nat) :=
    step (λ _ w _, (warning_result promote,w ++ [Warn],pending (warning_result promote)))
      ignore ignore.

  Definition drop : binding Σ nat unit :=
    step (λ x w err, (tt,w ++ [Drop x err],err)) (@Some nat) ignore.

  Definition report : binding Σ Z (api_result Z nat) :=
    step (λ _ w _, (Raised overflow_id,w ++ [OverflowError],Some overflow_id)) ignore ignore.

  Definition execute order :=
    signed_binding report drop (HashInteger.payload_binding inspect)
      (acquire_binding inspect retain invoke (validate_binding inspect fail warn drop)) order.

  Lemma realize order : realizable (execute order).
  Proof.
    apply realize_method_signed; first apply realize_storage_read; apply realize_transition.
  Qed.

  Lemma inspect_spec : ⊢ integer_view_spec current hold proto inspect.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". iFrame. iPureIntro.
    unfold observes_integer. simpl. destruct (x =? temporary)%nat; simpl; tauto.
  Qed.

  Lemma retain_spec : ⊢ index_retain_spec proto current hold retain.
  Proof.
    iIntros "!>" (x w v Hv) "Hx Hw".
    change ((if Nat.eqb x temporary then Some n else None) = Some v) in Hv.
    destruct (Nat.eqb_spec x temporary) as [->|]; last discriminate.
    iApply (run_transition with "Hw []"); [done|apply check_live_exact; vm_compute; done|done|].
    iIntros "Hw Hy". by iFrame.
  Qed.

  Lemma invoke_spec : ⊢ index_method_spec methods proto current hold invoke.
  Proof.
    iIntros "!>" (x w _) "Hx Hw".
    have Ha := method_answer n promote x w.
    iApply (run_transition with "Hw []").
    - unfold answer. destruct (lookup w x); [done|apply check_live_exact; vm_compute; done].
    - unfold answer. destruct (lookup w x); [apply check_live_exact; vm_compute; done|done].
    - done.
    - iIntros "Hw Hobj". iExists (answer x w).2. iSplit; first by iPureIntro; apply Ha.
      iFrame "Hw Hx". by destruct (answer x w).1.
  Qed.

  Lemma fail_spec : ⊢ invalid_index_spec current hold proto fail.
  Proof.
    iIntros "!>" (x w _) "Hx Hw".
    iApply (run_transition with "Hw []"); [apply check_live_exact; vm_compute; done|done|done|].
    iIntros "Hw _". iExists w. iFrame "Hx Hw". iPureIntro. by exists type_error_id.
  Qed.

  Lemma warn_spec : ⊢ index_warning_spec current hold proto warn.
  Proof.
    iIntros "!>" (x w v Hseen) "Hx Hw".
    iApply (run_transition with "Hw []").
    - destruct promote; [apply check_live_exact; vm_compute; done|done].
    - done.
    - done.
    - iIntros "Hw _". iExists (w ++ [Warn]). iFrame "Hx Hw". iSplit; first done.
      destruct promote; first done. iPureIntro. exact (proj1 Hseen).
  Qed.

  Lemma drop_spec : ⊢ drop_value_spec current hold (release_index proto) drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iAssert (⌜available pool err⌝)%I as %Hlive.
    { destruct err as [e|]; last done.
      iDestruct "Hw" as (rs) "(Hs & _ & He)". by iApply (root_live with "Hs He"). }
    iApply (run_transition γ pool η _ (@Some nat) _ x w err _ with "Hw Hx"); [done|done|].
    iIntros "Hw _". iExists (w ++ [Drop x err]). by iFrame.
  Qed.

  Lemma report_contract : ⊢ report_spec (profile n promote) current report.
  Proof.
    iIntros "!>" (v w _) "Hw".
    iApply (run_transition with "Hw []"); [apply check_live_exact; vm_compute; done|done|done|].
    iIntros "Hw _". iExists (w ++ [OverflowError]). iFrame "Hw".
    iPureIntro. by exists overflow_id.
  Qed.

  Theorem contract order :
    ⊢ unary_spec current (logical_handle hold) (signed (profile n promote) order) (execute order).
  Proof.
    iApply implement_method_signed.
    - iApply report_contract.
    - iApply drop_spec.
    - iApply inspect_spec.
    - iApply retain_spec.
    - iApply invoke_spec.
    - iApply fail_spec.
    - iApply warn_spec.
  Qed.

  Lemma run_exact order out after :
    effect_at (signed (profile n promote) order source) [] out after ->
    hold source -∗ current [] None -∗
    run (execute order) source (λ r,
      ⌜r = out⌝ ∗ hold source ∗ current after (pending out))%I.
  Proof.
    iIntros (Htrace) "Hx Hw".
    iApply (run_unary current (logical_handle hold) (signed (profile n promote) order)
      (execute order) source source [] with "[] [Hx] Hw").
    - iApply contract.
    - by iFrame.
    - iIntros (r w Hstep) "[_ Hx] Hw". apply Htrace in Hstep as [-> ->]. by iFrame.
  Qed.

  Lemma execute_exact order out after :
    effect_at (signed (profile n promote) order source) [] out after ->
    hold source -∗ current [] None ==∗ hold source ∗ current after (pending out).
  Proof.
    iIntros (Htrace) "Hx Hw".
    iPoseProof (run_exact _ _ _ Htrace with "Hx Hw") as "H".
    iMod (realize order source _ with "H") as (r ->) "H". done.
  Qed.
End Execution.

Section Scenarios.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Local Notation current γ η := (state (W:=history) γ pool η).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η, root γ source ∗ current γ η [] None.
  Proof.
    iMod (bootstrap_graph pool ∅ pool_closed) as (γ) "([Hs _] & _ & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (root_acquire γ _ _ source with "Hs") as "[Hs Hx]".
    { apply check_live_exact. vm_compute. done. }
    iMod (ghost_var_alloc (([] : history),(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hx". iExists _. by iFrame.
  Qed.

  (* A checked success may itself be the ABI error sentinel. *)
  Lemma minus_one (order : conversion_order) γ η :
    root γ source -∗ current γ η [] None -∗
    run (execute γ η (-1)%Z false order) source (λ out,
      ⌜out = Returned (-1)%Z⌝ ∗ root γ source ∗ current γ η (observed None) None)%I.
  Proof.
    apply (run_exact γ η (-1)%Z false order). apply fitting_trace. vm_compute. done.
  Qed.

  Lemma excess (order : conversion_order) γ η n :
    ~in_field true 64 n ->
    root γ source -∗ current γ η [] None ==∗
    root γ source ∗ current γ η (overflow_trace order) (Some overflow_id).
  Proof. intros Hbig. exact (execute_exact γ η n false order _ _ (large_trace order n Hbig)). Qed.

  Lemma rejected (order : conversion_order) γ η (n : Z) :
    root γ source -∗ current γ η [] None -∗
    run (execute γ η n true order) source (λ out, ⌜out = Raised warning_id⌝ ∗
      root γ source ∗ current γ η (observed (Some warning_id)) (Some warning_id))%I.
  Proof. apply (run_exact γ η n true order). apply warning_trace. Qed.
End Scenarios.
