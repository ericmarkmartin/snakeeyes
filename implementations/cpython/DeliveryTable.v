From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace NativeFraming NativeReclaim
  NativeStart NativeLend.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices ExceptionCode ReleaseCode
  ThreadSupply DispatchLink DispatchRelayWP DispatchInstance ReplyService CheckCallFrame
  OccurrenceLabels OccurrenceService PendingFields ProbeBinding VectorImage VectorProbe
  VectorProbeInstance ProbeRelay ProbeInstallation ProbeStorage ProbeTable DeliveryHeap
  RaiseCompletion PublicRaise.

(* The same installed table and clear initial thread serve success and
   failure. The generated setter uses TLS and passes the returned
   pointer to the internal setter. The old exception is null. *)
Definition delivery_table s :=
  {| st_heap := delivery_heap s;
     st_fntbl := <[432 := impl_PyErr_SetRaisedException (fn_loc 384) (fn_loc 160)]>
       (<[384 := setter_body 400]> (<[400 := impl_Py_XDECREF (fn_loc 416)]>
         (reader_table s true).(st_fntbl))) |}.

Definition deliver_error (e : nat) :=
  public_setter 432 (address_of probe_pointers e).

Lemma delivery_link s : public_link 432 160 384 400 416 reader_tls (delivery_table s).
Proof. by repeat split. Qed.

Lemma delivery_lookup s : probe_link 192 448 368 464 (delivery_table s).
Proof. by repeat split. Qed.

Lemma delivery_thread s : thread_link (public_sites probe_sites) (delivery_table s).
Proof.
  right. exists reader_tls,0%nat. split; first done. split.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 104.
  - apply delivery_tls.
Qed.

Lemma delivery_dispatch s w :
  relay_ready symbols_here probe_sites (delivery_table s)
    (call_link probe_pointers probe_sites (probe_pick s) (delivery_table s) w 11%nat).
Proof.
  split; first done. split; first done. split; first apply delivery_thread.
  split; first done. split.
  - exact (image_ready probe_sites (delivery_table s) probe_object (probe_target s) 448 368 464
      probe_class (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s)
      (delivery_lookup s)
      (vector_image_grows _ _ _ _ _ _ _ _ _ (delivery_image s) (probe_image s))).
  - split; first by right. split.
    + right. exists checker_symbols. split; first done. split; first done.
      right. exists 368. by split.
    + split; first done. intros u x a Ha. destruct s; inversion Ha. by split; [done|discriminate].
Qed.

Lemma delivery_success s : reader_installation s (Returned 6%nat) (delivery_table s).
Proof.
  constructor; [apply delivery_image|apply delivery_lookup|apply delivery_dispatch|].
  split.
  - right. exists 46,(Allocation 2144 16 true HeapAlloc). by vm_compute; repeat split.
  - apply (pending_grows _ _ _ _ _ _ (delivery_grows s)). right. apply reader_clear.
Qed.

Lemma delivery_test s σ :
  extends_heap (delivered_heap s) σ.(st_heap) ->
  test_ready probe_pointers probe_sites (Raised 7%nat) σ.
Proof.
  intros H. split.
  - right. apply (growing_bounds _ _ _ _ H).
    exists 3,(Allocation 1024 416 true HeapAlloc). by vm_compute; repeat split.
  - apply (pending_grows _ _ _ _ _ _ H). right. apply delivered_pending.
Qed.
