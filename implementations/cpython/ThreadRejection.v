From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeCells NativeWrite NativeAdequacy
  NativeFields NativeValidity NativeFieldUpdate NativeFraming NativeReclaim NativeAvailability
  NativeActivation NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy NestedInstance VectorServices ReplyService
  PendingFields NestedStack DispatchHeap DispatchBinding DispatchInstance ThreadStorage.

Local Open Scope nat_scope.

(* The missing-call service transfers an already owned exception.
   It writes the instance into the live interpreter thread. This is
   a runtime transition, with no assumption about a C raising body. *)
Definition install_error σ :=
  updated (indicator_cell dispatch_sites) (val_of_loc NULL_loc) (val_of_loc (handle 7)) σ.

Definition thread_reject : chain_fallback :=
  λ _ _ w plan u, plan = (Raised 7,None) ∧ u = (w.1,install_error w.2).

Lemma raised_fields h :
  extends_heap fault_base h ->
  field_bytes h (indicator_cell dispatch_sites) (val_of_loc (handle 7)) ->
  heap_state_loc_in_bounds (handle 0) 0 h ∧
    pending_fields handles dispatch_sites (Some 7) h.
Proof.
  intros Hgrow Hfield.
  have Hb := growing_bounds _ _ (handle 7) 0 Hgrow (proj1 fault_type).
  have Hview := proj2 fault_type. destruct Hview as (Hl & Htype & Hbytes).
  split.
  - apply (growing_bounds _ _ _ _ Hgrow).
    exists 3,(Allocation 1024 16 true HeapAlloc). by vm_compute; repeat split.
  - split.
    + split; first exact (proj1 (proj1 thread_clear)). split; last done.
      have Hv : valid_ptr (indicator_cell dispatch_sites) h.
      { apply (readable_pointer {|st_heap := h; st_fntbl := ∅|} _ (val_of_loc (handle 7))
          (proj2 (proj2 Hgrow))); last discriminate.
        eapply bytes_lookup; [exact (proj1 Hfield)|by eexists]. }
      exact (proj2 Hv).
    + split; first done. split; first done. split; first by eapply growing_bounds.
      apply (fields_grow _ _ (proj1 Hgrow) (proj1 (proj2 Hgrow))).
      exact Hbytes.
Qed.

Lemma install_error_spec σ next :
  activation full_heap σ.(st_heap) next ->
  rejected handles dispatch_sites 1 nested_tail σ next (install_error σ) ∧
  (∀ k, capacity σ k -> capacity (install_error σ) k).
Proof.
  intros Hactive.
  destruct (activation_store _ _ HeapAlloc _ thread_prefix (val_of_loc NULL_loc)
    thread_suffix _ (val_of_loc (handle 7)) _ _ σ (val_of_loc NULL_loc)
    fault_valid ltac:(discriminate) live_blocks Hactive eq_refl)
    as (Hold & Hfield & Hgrow & Hreturn).
  destruct (raised_fields _ Hgrow Hfield) as [Hclass Herr].
  split.
  - split; first done. split; last done. split; by right.
  - intros k. apply store_capacity; [done|exact Hold].
Qed.

Lemma reject_updates_thread start :
  start.(st_heap) = full_heap ->
  rejection_rule handles dispatch_sites start 1 nested_tail thread_reject.
Proof.
  intros Hheap σ next log [_ Hactive]. rewrite Hheap in Hactive.
  exists None,(install_error σ). split; first done.
  exact (proj1 (install_error_spec _ _ Hactive)).
Qed.

Lemma thread_reject_run start future :
  start.(st_heap) = full_heap -> rejection_path start future thread_reject.
Proof.
  intros Hheap σ next log k [_ Hactive] (extra & a & _ & _ & _ & Hroom).
  rewrite Hheap in Hactive.
  exists None,(install_error σ),(install_error σ). split; first done. split; first done.
  apply (proj2 (install_error_spec _ _ Hactive)). by exists a.
Qed.
