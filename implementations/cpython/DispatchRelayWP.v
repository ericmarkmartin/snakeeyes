From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeReturn
  NativeLocals NativeSteps NativeInitialize NativeLocalsWP NativeWP NativePairWP
  NativeStackStorage NativeActivation NativeAvailability NativeFraming NativeReclaim.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions RelayWP.
From SnakeEyes.CPython Require Import NoArgsSteps NoArgsRelay VectorServices DispatchLink DispatchWP ReplyService ReplyCall
  ThreadSupply MaskService DispatchLookup.

Definition relay_ready syms c σ (dispatch : Prop) :=
  σ.(st_fntbl) !! relay_at syms = Some (method_body syms Relay) ∧
  σ.(st_fntbl) !! invoke_at syms = Some (wrapper (public_sites c)) ∧
  thread_link (public_sites c) σ ∧ dispatch.

Definition full_link {W Id} syms c (pick : W -> Id -> option addr) σ :=
  relay_ready syms c σ (dispatch_link c pick σ).

(* An installed slot lookup consumes a condition on the object heap.
   Carry that condition over the two frames that precede dispatch. *)
Lemma enter_call_link {W Id} (ptr : pointers Id) c (pick : W -> Id -> option addr) σ w x h :
  call_link ptr c pick σ w x -> extends_heap σ.(st_heap) h ->
  call_link ptr c pick (entry_state σ h) w x.
Proof.
  intros (Hfn & Hready & Hrest) (Hbytes & Hcells & _).
  split; first done. split; last done.
  unfold lookup_ready in *. cbn [entry_state st_heap st_fntbl].
  case_match; last done. intros k (Hmore & Halloc & Hinv).
  apply (Hready k). split; [by etransitivity|].
  split; [by etransitivity|done].
Qed.

Lemma full_link_grows {W Id} syms c (pick : W -> Id -> option addr) σ τ :
  τ.(st_fntbl) = σ.(st_fntbl) -> σ.(st_heap).(hs_heap) ⊆ τ.(st_heap).(hs_heap) ->
  full_link syms c pick σ -> full_link syms c pick τ.
Proof.
  intros Htable Hmore (Hrelay & Hwrap & Hget & Hvector).
  split; first by rewrite Htable. split; first by rewrite Htable.
  split; first exact (thread_link_grows _ _ _ Htable Hmore Hget).
  by unfold dispatch_link, dispatch_link_with, mask_link, reply_link; rewrite Htable.
Qed.

Definition outer_returns syms c a b d l : return_rule :=
  λ φ, after_release (wrapper_frame (public_sites c) d l)
    (after_release (pair_frame (method_body syms Relay) a b) φ).

Lemma wrapper_activation syms c σ a b hs d l p hv :
  pair_storage (method_body syms Relay) NULL_loc p σ a b hs ->
  local_pair (entry_state σ hs) d l p (val_of_loc (dispatch_thread c)) hv ->
  activation σ.(st_heap) hv (outer_returns syms c a b d l).
Proof.
  intros Hpair Hlocal.
  apply (compose_activation _ hs _
    (after_release (pair_frame (method_body syms Relay) a b))
    (after_release (wrapper_frame (public_sites c) d l))).
  - apply activate_release. rewrite -(app_nil_r (rf_locs _)).
    exact (stacked_pair _ σ [] (method_body syms Relay) _ _ _ _ _ (StackBase _) eq_refl Hpair).
  - apply activate_release.
    exact (local_stacked _ _ [] _ _ _ _ _ (StackBase _) Hlocal).
Qed.

Section Relay.
  Context {W Id Frame A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame callback.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable fallback : resolution (W * state) Id.
  Local Notation sites := (public_sites c).
  Local Notation launch := (method_entry ptr syms).
  Local Notation imports := (vector_service ptr c pick).
  Local Notation native := (native_with_resolver ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation relay := (method_body syms Relay).
  Local Notation object x := (address_of ptr x).
  Local Notation frame a b := (pair_frame relay a b).
  Local Notation ret a b := (returning (frame a b)).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Local Notation thru := (wp_proceeds choose python ptr launch imports fallback δ).
  Local Notation entry := (stack_call p δ).

  (* The Python callback owns no caller stack slots. Its
     obligations on return are the composed resumption for all three
     pending C frames and the bounds needed by an installed checker. *)
  Theorem wp_dispatched_relay_with_lookup f x w σ post :
    choose f [x] (w,σ) = NativeEntry Relay ->
    relay_ready syms c σ (call_link ptr c pick σ w x) ->
    heap_state_invariant σ.(st_heap) ->
    token ((w,σ),None) -∗
    (∀ h next, ⌜activation σ.(st_heap) h next⌝ -∗
       token ((w,entry_state σ h),None) -∗
       run entry (x,[]) (frame_reply δ (with_test ptr c (via_activation σ next post)))) -∗
    run entry (f,[x]) (frame_reply δ (with_test ptr c post)).
  Proof.
    iIntros (Hsel (Hfn & Hwrap & Hget & Hdispatch) Hvalid) "Ht Hcall".
    iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ (w,σ) with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    iApply (wp_enter_pair choose python ptr launch imports fallback δ (relay_at syms)
      relay NULL_loc (object x) σ w ks Φ Hfn eq_refl eq_refl with "Ht").
    iIntros (a b hs Hpair) "Ht".
    iApply (thru _ _ _ _ _ _ _ _ (relay_load ptr syms imports x σ a b hs w Hpair)
      with "Ht"). iIntros "Ht".
    have Hv : Forall2 has_layout_val [object_value ptr x] (f_args (wrapper sites)).*2.
    { constructor; [apply val_of_loc_n_length|done]. }
    iApply (wp_enter_frame choose python ptr launch imports fallback δ (ret a b)
      (invoke_at syms) (wrapper sites) [object_value ptr x] (entry_state σ hs)
      _ _ _ _ Hwrap Hv with "Ht").
    iIntros (args locals ht Hstorage) "Ht".
    destruct (local_frame (wrapper sites) (entry_state σ hs) args locals (object x) ht
      eq_refl eq_refl Hstorage) as (d & l & -> & -> & Hlocal).
    iApply (thru _ _ _ _ _ _ _ _ (thread_wrapper ptr c pick w (ret a b)
      _ _ _ σ a b hs d l ht Hget Hpair Hlocal) with "Ht").
    iIntros "Ht".
    pose (mid := entry_state σ (initialized sites ht l)).
    pose (outer := outer_returns syms c a b d l).
    have Hsaved : activation σ.(st_heap) mid.(st_heap) outer.
    { exact (wrapper_activation syms c _ _ _ _ _ _ _ _ Hpair
        (local_written _ _ _ _ (thread_ptr sites) _ Hlocal)). }
    have Hlink := enter_call_link _ _ _ _ _ _ _ Hdispatch
      (activated_extends _ _ _ Hvalid Hsaved).
    iApply (wp_dispatcher_with_lookup choose python ptr launch c pick fallback δ
      (return_to sites d l (ret a b)) x w mid
      (via_frame (wrapper_frame sites d l) (via_frame (frame a b) post))
      ks Φ Hlink (activated_valid _ _ _ Hvalid Hsaved) with "Ht [Hcall]").
    - iIntros (h next Hnext) "Ht".
      iPoseProof ("Hcall" $! h (λ φ, next (outer φ)) with "[%] Ht") as "Hinner".
      { exact (compose_activation _ _ _ _ _ Hsaved Hnext). }
      iApply (run_wand with "Hinner").
      iIntros (r) "H". iDestruct "H" as ([u s]) "[Ht H]".
      iDestruct "H" as "[%Htest H]". iDestruct "H" as (φ v [Heq Hret]) "Hpost".
      iExists (u,s). iFrame "Ht". iSplitR; first done. iExists (outer φ),v. iSplitR; first done.
      iIntros (back Hback (t & Hinner & τ & Houter & Hφ)).
      iExists t. iSplitR; first done. iExists τ. iSplitR; first done.
      iApply ("Hpost" with "[%] [//]").
      rewrite (proj2 Houter) (proj2 Hinner). exact Hback.
    - iIntros (r u back Htest) "Ht H".
      iDestruct "H" as (t Hinner) "H". iDestruct "H" as (τ Houter) "Hpost".
      iApply (wp_reduction choose python ptr launch imports fallback δ (ret a b)
        _ _ _ _ u (pending r) _ _ (close_reduction _ (exit_value ptr r) _ _ Hinner) with "Ht").
      iIntros "Ht".
      iApply (wp_free_frame choose python ptr launch imports fallback δ (frame a b)
        r t τ u _ _ Houter with "Ht").
      iIntros "Ht". iApply "Hk". iExists (u,τ). iFrame. iPureIntro.
      exact (test_after _ _ _ _ _
        (return_trans _ _ _ (release_change _ _ _ Hinner) (release_change _ _ _ Houter)) Htest).
  Qed.

  Theorem wp_dispatched_relay f x w σ post :
    choose f [x] (w,σ) = NativeEntry Relay -> full_link syms c pick σ ->
    heap_state_invariant σ.(st_heap) ->
    token ((w,σ),None) -∗
    (∀ h next, ⌜activation σ.(st_heap) h next⌝ -∗
       token ((w,entry_state σ h),None) -∗
       run entry (x,[]) (frame_reply δ (with_test ptr c (via_activation σ next post)))) -∗
    run entry (f,[x]) (frame_reply δ (with_test ptr c post)).
  Proof.
    intros Hsel (Hfn & Hwrap & Hget & Hlink).
    apply wp_dispatched_relay_with_lookup; first done.
    split; first done. split; first done. split; first done.
    by apply imported_link.
  Qed.
End Relay.
