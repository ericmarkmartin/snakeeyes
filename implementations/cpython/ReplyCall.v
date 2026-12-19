From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Language Execution StackWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePaths
  NativeCapacity NativeFraming NativeAvailability.
From SnakeEyes.CPython Require Import CheckCallFrame VectorServices ReplySteps ReplyService PendingFields.

Lemma test_after {Id} (ptr : pointers Id) c r σ τ :
  return_change σ τ -> test_ready ptr c r σ -> test_ready ptr c r τ.
Proof.
  intros Hchange [[H|H] Hview]; split; try exact (pending_after _ _ _ _ _ Hchange Hview);
    destruct Hchange as [Htable Hbound _ _].
  - left. by rewrite Htable.
  - right. by apply Hbound.
Qed.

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
    intros Hlink Hsep Hvalid Htest Hspace.
    have Hpath := checked_body ptr c pick w true K x r σ Hlink Hsep Hvalid Htest (λ _, Hspace).
    destruct (follows_run choose python ptr launch imports fallback _ _ _ _ _ Hpath)
      as (q & τ & (-> & h & -> & Hmore & Hsame) & Hrun).
    by exists h.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation code e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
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
    have Hpath := checked_body ptr c pick w false K x r σ Hlink Hsep Hvalid Htest ltac:(discriminate).
    iApply (wp_follows choose python ptr launch imports fallback _ _ _ δ _ _ _ _ Hpath with "Ht").
    iIntros (q τ (-> & h & -> & Hmore & Hsame)) "Ht".
    by iApply ("Hk" $! h with "[//] [//] Ht").
  Qed.
End Nested.
