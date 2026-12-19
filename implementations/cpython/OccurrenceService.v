From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeSteps
  NativePaths NativeWordSpace NativeReadOnly NativeFields NativeFraming NativeReclaim.
From SnakeEyes.CPython Require Import ExceptionCode VectorServices PendingFields
  OccurrenceLabels OccurrenceType OccurrenceSteps.

(* Missing entries use the logical service. Otherwise both functions
   execute under the checker's live C evaluation context. *)
Definition occurrence_link c (ft : gmap addr function) :=
  ft !! occurred_at c = None ∨ ∃ at_type,
    ft !! occurred_at c = Some (occurrence_body at_type) ∧
    ft !! at_type = Some impl_Py_TYPE.

Definition occurrence_slots c (ft : gmap addr function) :=
  if ft !! occurred_at c is Some _ then 2%nat else 0%nat.

Section Service.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable w : W.
  Variable finite : bool.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation path err := (follows imports w err finite).

  Theorem read_occurrence K err σ :
    occurrence_link c σ.(st_fntbl) ->
    heap_state_invariant σ.(st_heap) ->
    pending_ready ptr c err σ.(st_fntbl) σ.(st_heap) ->
    (finite = true -> word_space σ.(st_heap) (occurrence_slots c σ.(st_fntbl))) ->
    path err (read_exit σ (plug K (of_val (val_of_loc (current_type c err)))))
      (plug K (invoke_c (occurred_at c) [val_of_loc (dispatch_thread c)])) σ.
  Proof.
    intros [Habsent|(at_type & Hfn & Htype)] Hvalid Hready Hroom.
    - eapply Advance; first exact (DoImport _ _ _ K _ _ σ _ _ _ Habsent
        (occurred_effect ptr c pick w err) (AtRest _ _ _ _ _)).
      apply Finish. split; first done. exists σ.(st_heap). split; first by destruct σ.
      by apply read_only_self.
    - destruct Hready as [H|Hview]; first congruence.
      unfold occurrence_slots in Hroom. rewrite Hfn in Hroom.
      refine (read_arguments imports w err finite K _ (occurrence_body at_type)
        [val_of_loc (dispatch_thread c)] σ 1 _ Hfn eq_refl
        ltac:(repeat constructor) ltac:(repeat constructor) Hvalid Hroom _).
      intros args hs Ha Hr Hgrow Hrest Hclose.
      destruct (one_pointer _ (dispatch_thread c) _ Ha Hr) as (a & -> & Hl & Harg).
      pose (mid := entry_state σ hs).
      have Hfields : pending_fields ptr c err hs.
      { eapply (pending_kept _ _ _ σ.(st_heap)); [| |exact Hview].
        - intros l n. exact (growing_bounds _ _ _ _ Hgrow).
        - exact (fields_grow _ _ (proj1 Hgrow) (proj1 (proj2 Hgrow))). }
      have Hinv := proj2 (proj2 Hgrow).
      eapply Advance; first exact (test_pending imports w ptr c at_type a K mid err Hfields Hl Harg).
      destruct err as [e|].
      + destruct Hfields as (Hcell & _ & Hclass).
        eapply Advance; first exact (call_class imports w ptr c at_type a K mid e Hcell Hl Harg).
        eapply follows_bind; first exact (read_class imports w (Some e) finite
          (class_return at_type a K) at_type (address_of ptr e) (exception_class c) mid
          Htype Hinv Hclass Hrest).
        intros q τ (-> & t & -> & Hmore).
        destruct (Hclose t Hmore) as (out & Hfree & Hout).
        eapply Advance; first exact (return_class imports w c at_type a K
          (entry_state σ t) e _ Hfree).
        by apply read_finish.
      + destruct (Hclose _ (read_only_self _ Hinv)) as (out & Hfree & Hout).
        eapply Advance; first exact (return_clear imports w at_type a K mid _ Hfree).
        by apply read_finish.
  Qed.
End Service.
