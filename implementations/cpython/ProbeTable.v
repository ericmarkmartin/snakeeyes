From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace NativeStart NativeCells NativeFraming.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices ExceptionCode
  ThreadSupply DispatchLink DispatchRelayWP DispatchInstance ReplyService CheckCallFrame
  OccurrenceLabels OccurrenceService ProbeBinding VectorImage VectorProbe
  VectorProbeInstance ProbeRelay ProbeInstallation ProbeSpace ProbeStorage.

(* Install TLS and reply checking independently of the slot image.
   The physical indicator is clear throughout a successful read. On
   failure use the mixed stack's pending identity as the service. *)
Definition reader_table s (physical : bool) :=
  let fs := <[160 := impl__PyThreadState_GET reader_tls]>
              (<[240 := check_body checker_symbols]> (probe_start s).(st_fntbl)) in
  {| st_heap := reader_heap s physical;
     st_fntbl := if physical then <[272 := occurrence_body 368]> fs else fs |}.

Lemma reader_table_lookup s b : probe_link 192 448 368 464 (reader_table s b).
Proof. by destruct b; repeat split. Qed.

Lemma reader_table_reply s b : reply_link probe_sites (reader_table s b).
Proof.
  right. exists checker_symbols. split; first by destruct b. split; first done.
  destruct b; last by left. right. exists 368. by split.
Qed.

Lemma reader_table_thread s b : thread_link (public_sites probe_sites) (reader_table s b).
Proof.
  right. exists reader_tls,0%nat. split; first by destruct b. split.
  - unfold has_layout_loc, aligned_to. case_match; last done. by exists 104.
  - apply reader_word_live.
Qed.

Lemma reader_table_dispatch s b w :
  relay_ready symbols_here probe_sites (reader_table s b)
    (call_link probe_pointers probe_sites (probe_pick s) (reader_table s b) w 11%nat).
Proof.
  split; first by destruct b. split; first by destruct b. split; first apply reader_table_thread.
  split; first by destruct b. split.
  - exact (image_ready probe_sites (reader_table s b) probe_object (probe_target s) 448 368 464
      probe_class (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s)
      (reader_table_lookup s b)
      (vector_image_grows _ _ _ _ _ _ _ _ _ (reader_extends s b) (probe_image s))).
  - split; first by right; destruct b. split; first apply reader_table_reply.
    split; first by destruct b. intros u x a Ha. destruct s; inversion Ha.
    split; [by destruct b|discriminate].
Qed.

Lemma reader_table_space s b : reader_space s (reader_table s b).
Proof.
  exact (probe_room s (reader_table s b) (reader_extends s b) (reader_below s b) (reader_fresh s b)).
Qed.

Lemma reader_success_table s b : reader_installation s (Returned 6%nat) (reader_table s b).
Proof.
  constructor; [apply reader_extends|apply reader_table_lookup|apply reader_table_dispatch|].
  split.
  - right. exists 46,(Allocation 2144 16 true HeapAlloc). by destruct b; vm_compute; repeat split.
  - destruct b; last by left. right. apply reader_clear.
Qed.

Lemma reader_error_table s : reader_installation s (Raised 7%nat) (reader_table s false).
Proof.
  constructor; [apply reader_extends|apply reader_table_lookup|apply reader_table_dispatch|].
  split; last by left. right.
  exists 3,(Allocation 1024 416 true HeapAlloc). by vm_compute; repeat split.
Qed.

(* It would be unsound to discharge the physical check for failure by
   merely keeping the suspended native state. The indicator is still
   null even if the abstract exit already carries exception 7. *)
Lemma reader_error_needs_store s h :
  extends_heap (reader_heap s true) h ->
  ¬ test_ready probe_pointers probe_sites (Raised 7%nat)
      (entry_state (reader_table s true) h).
Proof.
  intros Hg [_ [Hnone|[[_ [_ [(i & Hi & Hbytes) _]]] _]]]; first discriminate.
  have Hclear := proj1 (reader_clear s).
  destruct Hclear as (_ & _ & (j & _ & Hnull) & _).
  unfold cell_bytes in Hnull,Hbytes.
  specialize (Hnull 624 ltac:(by vm_compute; split)).
  have H := lookup_weaken _ _ _ _ Hnull (proj1 Hg).
  specialize (Hbytes 624 ltac:(by vm_compute; split)).
  cbn [entry_state st_heap] in Hbytes.
  rewrite H in Hbytes. discriminate.
Qed.
