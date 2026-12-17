From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Language Execution StackWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeSteps NativeLocals
  NativeLocalsWP NativeCapacity NativeWords NativeFraming NativeReclaim NativeAvailability.
From SnakeEyes.CPython Require Import CheckCallFrame VectorServices ReplySteps ReplyService PendingFields.

Lemma test_after {Id} (ptr : pointers Id) c r σ τ :
  return_change σ τ -> test_ready ptr c r σ -> test_ready ptr c r τ.
Proof.
  intros Hchange [[H|H] Hview]; split; try exact (pending_after _ _ _ _ _ Hchange Hview);
    destruct Hchange as [Htable Hbound _ _].
  - left. by rewrite Htable.
  - right. by apply Hbound.
Qed.

Lemma helper_unchanged h :
  heap_state_invariant h -> extends_heap h h.
Proof. by split; last split. Qed.

Section Nested.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable fallback : positional (W * state) Id Id.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation body e := (body_run p (inr (Running e))).
  Local Notation check x r := (invoke_c (check_at c)
    (check_values c (address_of ptr x) (exit_value ptr r))).
  Local Notation answer r := (of_val (exit_value ptr r)).

  Lemma run_check K x r w σ :
    reply_link c σ -> (∀ y, pick w y ≠ Some (check_at c)) ->
    heap_state_invariant σ.(st_heap) -> test_ready ptr c r σ ->
    capacity σ (checker_space c σ) ->
    ∃ h, extends_heap σ.(st_heap) h ∧ h.(hs_heap) = σ.(st_heap).(hs_heap) ∧
      ∀ out after, body (plug K (answer r)) ((w,entry_state σ h),pending r) out after ->
        body (plug K (check x r)) ((w,σ),pending r) out after.
  Proof.
    intros Hlink Hsep Hvalid Htest Hspace. destruct Hlink as [Hfn|(env & Hfn & Henv & Ho)].
    - exists σ.(st_heap). split; first by apply helper_unchanged. split; first done.
      intros out after Hafter.
      apply (proceeds_run choose python ptr launch imports fallback _ _ _ _ _ _ _ _
        (DoImport _ _ _ K _ _ σ _ _ _ Hfn (checked_effect ptr c pick w x r Hsep) (AtRest _ _ _ _ _))).
      by destruct σ.
    - destruct Htest as [[H|Hb] Hview]; first congruence.
      unfold checker_space in Hspace. rewrite Hfn in Hspace.
      pose (args := check_values c (address_of ptr x) (exit_value ptr r)).
      destruct (reserve_word_frame _ _ _ 2 0 (check_body env) args eq_refl eq_refl
        ltac:(unfold args; destruct r; repeat constructor) ltac:(repeat constructor)
        ltac:(constructor) (capacity_reserve _ _ Hspace)) as (lo & hi & ls & locals & hs & Hs & _).
      destruct (checked_body ptr c pick w K (address_of ptr x) r env σ ls locals hs Henv Ho Hvalid Hb Hs)
          as (h & Hmore & Hsame & Hsteps).
      exists h. split; first done. split; first done. intros out after Hafter.
      apply (enter_frame_run choose python ptr launch imports fallback K _ _ _ σ _ _ _ w _
          _ _ Hfn (check_layout ptr c (address_of ptr x) r env) Hs).
      by apply (proceeds_run choose python ptr launch imports fallback _ _ _ _ _ _ _ _ Hsteps).
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation code e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Local Notation thru := (wp_proceeds choose python ptr launch imports fallback δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_check K x r w σ ks Φ :
    reply_link c σ -> (∀ y, pick w y ≠ Some (check_at c)) ->
    heap_state_invariant σ.(st_heap) -> test_ready ptr c r σ ->
    token ((w,σ),pending r) -∗
    (∀ h, ⌜extends_heap σ.(st_heap) h⌝ -∗ ⌜h.(hs_heap) = σ.(st_heap).(hs_heap)⌝ -∗
      token ((w,entry_state σ h),pending r) -∗ code (plug K (answer r)) ks Φ) -∗
    code (plug K (check x r)) ks Φ.
  Proof.
    iIntros (Hlink Hsep Hvalid Htest) "Ht Hk".
    destruct Hlink as [Hfn|(env & Hfn & Henv & Ho)].
    - iApply (thru _ _ _ _ _ _ _ _ (DoImport _ _ _ K _ _ σ _ _ _
        Hfn (checked_effect ptr c pick w x r Hsep) (AtRest _ _ _ _ _)) with "Ht").
      iIntros "Ht". destruct σ as [h ft]. iApply ("Hk" $! h with "[%] [//] Ht").
      by apply helper_unchanged.
    - destruct Htest as [[H|Hb] Hview]; first congruence.
      iApply (wp_enter_frame choose python ptr launch imports fallback δ K
        _ _ _ _ _ _ _ _ Hfn (check_layout ptr c (address_of ptr x) r env) with "Ht").
      iIntros (ls locals hs Hs) "Ht".
      destruct (checked_body ptr c pick w K _ r env σ ls locals hs Henv Ho Hvalid Hb Hs)
        as (h & Hmore & Hsame & Hsteps).
      iApply (thru _ _ _ _ _ _ _ _ Hsteps with "Ht"). iIntros "Ht".
      by iApply ("Hk" $! h with "[//] [//] Ht").
  Qed.
End Nested.
