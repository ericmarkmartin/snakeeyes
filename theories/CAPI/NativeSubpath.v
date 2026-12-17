From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeCells NativeRead NativeClosed
  NativeSegment NativeExtension.

(* Compose checked arithmetic with symbolic storage operations.
   Neither part needs to know the concrete caller's stack addresses. *)
Lemma path_segment K e σ next τ v υ :
  advances e σ next τ ->
  native_path (plug K next) τ v υ -> native_path (plug K e) σ v υ.
Proof.
  intros H Hpath. destruct (H no_caller (empty_separate _)) as [_ Hinside].
  by rewrite !without_caller in Hinside; apply Hinside.
Qed.

Lemma path_reduction K e σ q τ v υ :
  reduces e σ q τ ->
  native_path (plug K q) τ v υ -> native_path (plug K e) σ v υ.
Proof.
  intros H Hpath. eapply PathStep; last exact Hpath. apply under_context. by apply H.
Qed.

Lemma path_read K ot l v n σ out τ :
  has_layout_val v (ot_layout ot) -> has_layout_loc l (ot_layout ot) -> mem_cast_id v ot ->
  stack_bytes l v n σ.(st_heap).(hs_heap) ->
  native_path (plug K (of_val v)) σ out τ ->
  native_path (plug K (read_value ot Na1Ord l)) σ out τ.
Proof.
  intros Hv Hl Hcast Hb Hnext.
  refine (path_reduction K _ _ _ _ _ _ (read_value_first ot l v n σ Hv Hl Hb) _).
  refine (path_reduction K _ _ _ _ _ _ (read_value_second ot l v n
    (heap_fmap (heap_upd l v take_read) σ) Hv Hl Hcast (bytes_read _ _ _ _ Hb)) _).
  destruct σ as [[h m] ft]. unfold heap_fmap. cbn [st_heap hs_heap hs_allocs st_fntbl].
  by rewrite (bytes_restore _ _ _ _ Hb).
Qed.
