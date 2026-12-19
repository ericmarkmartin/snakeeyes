From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ExceptionDelivery.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeStart
  NativeActivation NativeUnchanged NativeFraming NativeFrozen NativePatch NativeDelivery.
From SnakeEyes.CPython Require Import ExceptionCode VectorServices Thread PublicRaise RaiseCompletion
  ReplyService VectorProbeInstance ProbeRelay ProbeStorage ProbeInstallation
  DeliveryHeap DeliveryTable.

Local Open Scope nat_scope.

(* The table and all the caller's bytes survive apart from the
   current_exception field, whose new value is the actual instance.
   State the same fact after the pending C returns as at the setter. *)
Theorem deliver_seven s σ next :
  σ.(st_fntbl) = (delivery_table s).(st_fntbl) ->
  activation (delivery_heap s) σ.(st_heap) next ->
  adequate (Λ:=c_lang) NotStuck (deliver_error 7) σ
    (λ _ τ, τ.(st_fntbl) = σ.(st_fntbl) ∧
      extends_heap (delivered_heap s) τ.(st_heap) ∧
      next (keeps_base (delivered_heap s)) (val_of_loc NULL_loc) τ).
Proof.
  intros Hft Hnext.
  refine (activation_patch _ _ _ _ _ delivery_value _ _ (delivery_valid s) Hnext
    (delivery_clear_bounds s) (proj1 (delivery_clear s)) eq_refl _).
  pose (base := cut_frozen (delivery_heap s) delivery_cell (val_of_loc NULL_loc)).
  have Hwrite : writes_pending (deliver_error 7) σ base
      (dispatch_thread probe_sites) delivery_error (val_of_loc NULL_loc).
  { apply (public_writes _ 160 384 400 416 reader_tls).
    - apply val_to_of_loc.
    - unfold has_layout_loc, aligned_to. case_match; last done. by exists 104.
    - exists 4,(Allocation 832 8 true GlobalAlloc). by vm_compute; repeat split.
    - apply delivery_tls_separate.
    - unfold public_link, setter_link. rewrite Hft. apply delivery_link. }
  have Hbounds : heap_state_loc_in_bounds (dispatch_thread probe_sites) (ly_size struct__ts) base.
  { exists 1,(Allocation 512 312 true HeapAlloc). by vm_compute; repeat split. }
  intros G. iIntros "Htable Hbase Hfield".
  iDestruct (frozen_bound _ _ _ Hbounds with "Hbase") as "#Ht".
  iApply (wp_wand with "[Htable Hbase Hfield]").
  { iApply (Hwrite nativeΣ G with "Htable Hbase"). iFrame "Ht Hfield".
    iPureIntro. exact (proj1 (proj1 (reader_clear s))). }
  iIntros (v) "[(_ & _ & $) $]".
Qed.
