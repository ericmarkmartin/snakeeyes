From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeFraming NativeReserve NativeCapacity
  NativeExtension NativeSupplement NativeSpace.
From SnakeEyes.CPython Require Import VectorServices ReplyService DispatchHeap
  VectorProbeInstance VectorProbePath ProbeReplay ProbeInstallation.

Local Open Scope Z_scope.

Lemma probe_footprint s i al :
  (probe_end s).(st_heap).(hs_allocs) !! i = Some al ->
  ((probe_heap s).(hs_allocs) !! i = Some al ∧ al.(al_alive) ∧ al_end al ≤ 4096) ∨
  (20 ≤ i < 32 ∧ 4096 ≤ al.(al_start) ∧ al_end al ≤ 8192).
Proof.
  have Hslots : Forall (λ j, (j < 12)%nat) (probe_slots s).
  { rewrite Forall_forall. intros j Hj. unfold probe_slots in Hj.
    apply elem_of_seq in Hj. destruct s; lia. }
  cbn [probe_end st_heap hs_allocs]. induction Hslots as [|j js Hj _ IH].
  - cbn [foldr]. intros H. left. split; first done.
    unfold probe_heap, probe_base in H. cbn [hs_allocs] in H.
    rewrite !lookup_insert_Some lookup_empty in H.
    destruct H as [[_ <-]|[_ [[_ <-]|[_ H]]]]; last done.
    + done.
    + by destruct s; vm_compute; split.
  - cbn [foldr probe_dead]. rewrite lookup_insert_Some. intros [[<- <-]|[_ H]].
    + right. unfold al_end. cbn [al_start al_len probe_slot slot snd].
      change (20 ≤ 20 + j < 32 ∧ 4096 ≤ 4096 + 16 * j ∧ 4096 + 16 * j + 8 ≤ 8192).
      lia.
    + by apply IH.
Qed.

(* An extra thread, TLS slot or result object can be installed in
   any part of the low region outside the original two objects.
   The witness reserves the old trace and fresh caller space above it. *)
Lemma probe_room s σ :
  extends_heap (probe_heap s) σ.(st_heap) ->
  below σ.(st_heap).(hs_allocs) 4096 ->
  (∀ i, 20 ≤ i < 32 -> σ.(st_heap).(hs_allocs) !! i = None) ->
  reader_space s σ.
Proof.
  intros Hg Hb Hi. have Hv := proj2 (proj2 Hg).
  apply (reserve_supplement σ _ _ 8192 _ Hg).
  - apply separate_supplement; first apply probe_valid. intros i al H.
    destruct (probe_footprint s _ _ H) as [(Hbase & Halive & _)|(Ha & Hlo & _)].
    + left. done.
    + right. split; first by apply Hi. intros p Hp. eapply (free_above _ _ _ Hv Hb). lia.
  - intros i al H. destruct (probe_footprint s _ _ H) as [(_ & _ & Hle)|(_ & _ & Hle)]; lia.
  - split; first by exists 1024. split; first by vm_compute. split.
    + unfold reader_pairs, checker_space. repeat case_match; by vm_compute.
    + intros p Hp. eapply (free_above _ _ _ Hv Hb). lia.
Qed.
