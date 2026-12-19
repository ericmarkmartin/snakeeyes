From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeClosed NativeUnder
  NativeSteps NativeLocals NativeFraming NativeActivation.
From SnakeEyes.CPython Require Import VectorServices NoArgsSteps DispatchStorage DispatchReserve
  DispatchSteps DispatchLabels MaskAdequacy MaskService.

Lemma mask_completion c σ d slot h current :
  mask_link c σ -> mask_run c σ slot (function_saved d slot h) current ->
  heap_state_invariant (function_saved d slot h) ->
  current = function_saved d slot h ∨ extends_heap (function_saved d slot h) current.
Proof.
  intros Hlink Hrun Hinv. destruct slot; first by left.
  unfold mask_run in Hrun. destruct Hlink as [Haddr|Haddr]; rewrite Haddr in Hrun.
  - by left.
  - right. have Hsafe := zero_mask_safe _ (entry_state σ (function_saved d None h)) Haddr Hinv.
    exact (proj2 (proj2 (native_path_result _ _ _ _ _ Hsafe Hrun))).
Qed.

Lemma masked_after_lookup c σ p d slot before h current :
  (h = before ∨ extends_heap before h) ->
  mask_link c σ -> mask_run c σ slot (function_saved d slot h) current ->
  heap_state_invariant σ.(st_heap) -> dispatch_layout d ->
  frame_storage (dispatch_body c) (vector_values (public_sites c) p)
    σ (ds_parameters d) (ds_locals d) before ->
  dispatch_snapshot c p d slot h current ∧
  activation σ.(st_heap) (callback_heap d slot current) (dispatch_reply c p d slot).
Proof.
  intros Hload Hlink Hrun Hinv Hl Hframe.
  apply (protect_dispatch_after c p d slot σ before h current); try done.
  apply (mask_completion c σ); try done.
  by destruct (dispatch_after_lookup c p d slot σ before h Hload Hinv Hl Hframe) as [(_ & _ & _ & _ & ? & _) _].
Qed.

Lemma masked_frame c σ p d slot h current :
  mask_link c σ -> mask_run c σ slot (function_saved d slot h) current ->
  heap_state_invariant σ.(st_heap) -> dispatch_layout d ->
  frame_storage (dispatch_body c) (vector_values (public_sites c) p)
    σ (ds_parameters d) (ds_locals d) h ->
  dispatch_snapshot c p d slot h current ∧
  activation σ.(st_heap) (callback_heap d slot current) (dispatch_reply c p d slot).
Proof. apply (masked_after_lookup c σ p d slot h h). by left. Qed.

Section Early.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable fallback : resolution (W * state) Id.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation native := (native_with_resolver ptr launch imports fallback).
  Local Notation prog := (mixed choose python native).
  Local Notation run e := (body_run prog (inr (Running e))).
  Local Notation thru := (proceeds_run choose python ptr launch imports fallback).

  Lemma from_cut K w x slot d σ h current out after :
    mask_link c σ -> mask_run c σ slot (function_saved d slot h) current ->
    dispatch_layout d -> dispatch_snapshot c (address_of ptr x) d slot h current ->
    run (ds_invoke c (address_of ptr x) d K slot) ((w,entry_state σ (callback_heap d slot current)),None)
      out after ->
    run (ds_cut c (address_of ptr x) d K slot) ((w,entry_state σ (function_saved d slot h)),None) out after.
  Proof.
    intros Hlink Hrun Hl Hpre Hbody. destruct slot as [a|].
    - change (current = function_saved d (Some a) h) in Hrun. by subst current.
    - pose (first := function_saved d None h).
      have Hfinish := proj2 (thru _ _ _ _ _ _ _ _
        (dispatcher_tail ptr c pick w x d K σ h current Hl Hpre)) Hbody.
      unfold mask_run in Hrun. destruct Hlink as [Haddr|Haddr]; rewrite Haddr in Hrun.
      + subst current. apply (run_service choose python ptr launch imports fallback
          (ds_mask c d K) _ _ (entry_state σ first) _ _ _ _ _ _ Haddr
          (mask_effect ptr c pick w)). done.
      + exact (run_path_in choose python ptr launch imports fallback
          (ds_mask c d K) _ _ w None _ _ out after Hrun Hfinish).
  Qed.
End Early.
