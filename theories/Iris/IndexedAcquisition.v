From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph Result Effects EffectTrace
  Integral MethodIndex IndexedInteger IndexedResult IndexedPool IndexedObservation.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing GraphBootstrap GraphTransition
  Realization StorageRead Methods Publication LengthConversion MethodIndex RealizeMethodIndex
  IndexedResult.

Definition issue (out : api_result nat nat) :=
  match out with Returned obj => Some obj | Raised _ => None end.
Definition kind cfg x :=
  if Nat.eqb x temporary then SubclassValue (number cfg) else
  if Nat.eqb x integer then ExactValue (number cfg) else NotInteger.

Lemma observation cfg w x :
  observes_integer (protocol cfg) w x (kind cfg x).
Proof.
  unfold kind, observes_integer. cbn [numbers protocol integer_payload exact_integer numbers_for].
  unfold payload. destruct (Nat.eqb_spec x temporary) as [->|Htmp]; first done.
  destruct (Nat.eqb_spec x integer) as [->|Hint]; done.
Qed.

Section Acquisition.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable cfg : plan.
  Local Notation hold := (root γ).
  Local Notation current := (state (W:=history) γ pool η).
  Local Notation proto := (protocol cfg).
  Local Notation m := (profile cfg).
  Local Notation step := (transition (W:=history) γ pool η).
  Local Notation ignore := (λ _, @None nat).

  Definition inspect := storage_read current (λ _ x, Some (kind cfg x)).
  Definition clone : binding Σ nat unit.
  Proof.
    refine {| run := λ x, run (step (λ _ w err, (tt,w,err)) ignore (λ _, Some x)) x |}.
    intros x. apply run_wand.
  Defined.
  Definition invoke : binding Σ nat (api_result nat nat) :=
    step (λ x w _, let r := answer x w in (r.1,r.2,pending r.1)) ignore issue.
  Definition fail : binding Σ nat (api_result (nat * Z) nat) :=
    step (λ _ w _, (Raised type_id,w,Some type_id)) ignore ignore.
  Definition warn : binding Σ nat (api_result unit nat) :=
    step (λ _ w _, (warn_result cfg,w ++ [Warn],pending (warn_result cfg))) ignore ignore.
  Definition drop : binding Σ nat unit :=
    step (λ x w err, (tt,w ++ [Drop x err],err)) (@Some nat) ignore.
  Definition acquire :=
    acquire_binding inspect clone invoke (validate_binding inspect fail warn drop).

  Lemma inspect_spec : ⊢ integer_view_spec current hold proto inspect.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". iFrame. iPureIntro. apply observation.
  Qed.

  Lemma clone_spec : ⊢ index_retain_spec proto current hold clone.
  Proof.
    iIntros "!>" (x w n Hv) "Hx Hw".
    iApply (run_transition γ pool η (λ _ w err, (tt,w,err)) ignore (λ _, Some x) x w None _
      with "Hw []"); [done| |done|].
    - destruct (number_of cfg x n Hv) as [[->| ->] _]; apply check_live_exact; vm_compute; done.
    - iIntros "Hw Hy". by iFrame.
  Qed.

  Lemma invoke_spec : ⊢ index_method_spec methods proto current hold invoke.
  Proof.
    iIntros "!>" (x w _) "Hx Hw". have Ha := method_answer cfg x w.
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
    iIntros "Hw _". iExists w. iFrame "Hx Hw". iPureIntro. by exists type_id.
  Qed.

  Lemma warn_spec : ⊢ index_warning_spec current hold proto warn.
  Proof.
    iIntros "!>" (x w n Hseen) "Hx Hw".
    iApply (run_transition with "Hw []").
    - unfold warn_result. destruct (promote cfg); [apply check_live_exact; vm_compute; done|done].
    - done.
    - done.
    - iIntros "Hw _". iExists (w ++ [Warn]). iFrame "Hx Hw". iSplit; first done.
      unfold warn_result. destruct (promote cfg); first done. iPureIntro. exact (proj1 Hseen).
  Qed.

  Lemma drop_spec : ⊢ drop_value_spec current hold (release m) drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iAssert (⌜available pool err⌝)%I as %Hlive.
    { destruct err as [e|]; last done.
      iDestruct "Hw" as (rs) "(Hs & _ & He)". by iApply (root_live with "Hs He"). }
    iApply (run_transition γ pool η _ (@Some nat) _ x w err _ with "Hw Hx"); [done|done|].
    iIntros "Hw _". iExists (w ++ [Drop x err]). by iFrame.
  Qed.

  Theorem acquire_contract : ⊢ acquire_index_spec current hold (index m) acquire.
  Proof.
    iApply implement_method_index.
    - iApply inspect_spec.
    - iApply clone_spec.
    - iApply invoke_spec.
    - iApply implement_validation.
      + iApply inspect_spec.
      + iApply fail_spec.
      + iApply warn_spec.
      + iApply drop_spec.
  Qed.

  Lemma realize : realizable acquire.
  Proof.
    apply realize_acquire_index.
    - apply realize_storage_read.
    - intros x Φ. exact (realize_transition (W:=history) (Σ:=Σ) γ pool η (λ _ w err, (tt,w,err))
        ignore (λ _, Some x) x Φ).
    - apply realize_transition.
    - apply realize_validate_index; first apply realize_storage_read; apply realize_transition.
  Qed.
End Acquisition.
