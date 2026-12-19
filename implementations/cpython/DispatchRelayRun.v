From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeReturn
  NativeLocals NativeSteps NativeInitialize NativeLocalsWP NativePairWP NativeActivation
  NativeCapacity NativeAvailability.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions.
From SnakeEyes.CPython Require Import NoArgsSteps NoArgsRelay VectorServices DispatchStorage
  DispatchLink DispatchRelayWP MaskService ReplyService ThreadSupply DispatchLookup.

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
  Local Notation m := (stack_semantics (mixed choose python native)).
  Local Notation relay := (method_body syms Relay).
  Local Notation object x := (address_of ptr x).
  Local Notation frame a b := (pair_frame relay a b).
  Local Notation ret a b := (returning (frame a b)).
  Local Notation thru := (proceeds_run choose python ptr launch imports fallback).

  (* The three pending C returns may need additional computation.
     Unwind in the actual callback heap, preserving the caller's
     continuation for the next outer invocation. *)
  Theorem run_dispatched_relay_with_lookup f x w σ a b hs d l ht cells h loaded current r u mid φ v :
    let inner := entry_state σ (initialized sites ht l) in
    choose f [x] (w,σ) = NativeEntry Relay ->
    relay_ready syms c σ (call_link ptr c pick inner w x) ->
    pair_storage relay NULL_loc (object x) σ a b hs ->
    local_pair (entry_state σ hs) d l (object x) poison_ptr ht ->
    heap_state_invariant inner.(st_heap) ->
    dispatch_layout cells ->
    frame_storage (dispatch_body c) (vector_values sites (object x))
      inner (ds_parameters cells) (ds_locals cells) h ->
    lookup_run c inner (object x) (pick w x) h loaded ->
    mask_run c inner (pick w x) (function_saved cells (pick w x) loaded) current ->
    call m x [] (w,entry_state inner (callback_heap cells (pick w x) current)) r (u,mid) ->
    mid.(st_fntbl) = σ.(st_fntbl) ->
    test_ready ptr c r mid -> capacity mid (checker_space c mid) ->
    dispatch_reply c (object x) cells (pick w x) (outer_returns syms c a b d l φ) v mid ->
    ∃ τ, call m f [x] (w,σ) r (u,τ) ∧ return_change mid τ ∧ φ v τ.
  Proof.
    intros inner Hsel (Hfn & Hwrap & Hget & Hdispatch) Hpair Hlocals Hvalid
      Hlayout Hframe Hquery Hmask Hcall Htable Htest Hroom Hpost.
    destruct (run_dispatch_with_lookup choose python ptr launch c pick fallback
      (return_to sites d l (ret a b)) x w inner cells h loaded current r u mid
      (outer_returns syms c a b d l φ) v Hdispatch Hvalid Hlayout Hframe Hquery Hmask Hcall Htable Htest Hroom Hpost)
      as (after & Hafter & (back & Hinner & τ & Houter & Hτ) & Hresume).
    exists τ. split; last first.
    { split; last done.
      exact (return_trans _ _ _ Hafter
        (return_trans _ _ _ (release_change _ _ _ Hinner) (release_change _ _ _ Houter))). }
    rewrite (call_selected m f [x] (w,σ) (NativeEntry Relay) Hsel).
    apply (run_pair choose python ptr launch imports fallback (relay_at syms)
      relay NULL_loc (object x) σ w r (u,τ) Hfn eq_refl eq_refl).
    exists a,b,hs. split; first done.
    apply (thru _ _ _ _ _ _ _ _ (relay_load ptr syms imports _ _ _ _ _ w Hpair)).
    have Hv : Forall2 has_layout_val [object_value ptr x] (f_args (wrapper sites)).*2.
    { constructor; [apply val_of_loc_n_length|done]. }
    apply (enter_frame_run choose python ptr launch imports fallback (ret a b)
      (invoke_at syms) (wrapper sites) [object_value ptr x] (entry_state σ hs) [d] [l] ht
      w None r (u,τ) Hwrap Hv (wrapper_storage sites _ _ _ _ _ Hlocals)).
    apply (thru _ _ _ _ _ _ _ _ (thread_wrapper ptr c pick w (ret a b)
      _ _ _ σ a b hs d l ht Hget Hpair Hlocals)).
    apply Hresume.
    apply (run_reduction choose python ptr launch imports fallback (ret a b)
      _ _ _ _ u (pending r) _ _ (close_reduction _ (exit_value ptr r) _ _ Hinner)).
    by apply (run_closing choose python ptr launch imports fallback (frame a b) r back u).
  Qed.

  Theorem run_dispatched_relay f x w σ a b hs d l ht cells h current r u mid φ v :
    let inner := entry_state σ (initialized sites ht l) in
    choose f [x] (w,σ) = NativeEntry Relay -> full_link syms c pick σ ->
    pair_storage relay NULL_loc (object x) σ a b hs ->
    local_pair (entry_state σ hs) d l (object x) poison_ptr ht ->
    heap_state_invariant inner.(st_heap) ->
    dispatch_layout cells ->
    frame_storage (dispatch_body c) (vector_values sites (object x))
      inner (ds_parameters cells) (ds_locals cells) h ->
    mask_run c inner (pick w x) (function_saved cells (pick w x) h) current ->
    call m x [] (w,entry_state inner (callback_heap cells (pick w x) current)) r (u,mid) ->
    mid.(st_fntbl) = σ.(st_fntbl) ->
    test_ready ptr c r mid -> capacity mid (checker_space c mid) ->
    dispatch_reply c (object x) cells (pick w x) (outer_returns syms c a b d l φ) v mid ->
    ∃ τ, call m f [x] (w,σ) r (u,τ) ∧ return_change mid τ ∧ φ v τ.
  Proof.
    intros inner Hsel (Hfn & Hwrap & Hget & Hlink) Hpair Hlocals Hvalid Hlayout Hframe.
    apply (run_dispatched_relay_with_lookup f x w σ a b hs d l ht cells h h current r u mid φ v);
      [done| |done|done|done|done|done|].
    - split; first done. split; first done. split; first done.
      apply imported_link. exact Hlink.
    - unfold lookup_run. cbn [entry_state st_fntbl].
      by rewrite (proj1 (proj2 Hlink)).
  Qed.
End Relay.
