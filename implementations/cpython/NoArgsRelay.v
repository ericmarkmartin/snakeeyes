From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeReturn
  NativeLocals NativeSteps NativeInitialize NativeLocalsWP NativePairWP.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions.
From SnakeEyes.CPython Require Import NoArgsSteps.

Definition wrapper_link syms c σ :=
  σ.(st_fntbl) !! relay_at syms = Some (method_body syms Relay) ∧
  σ.(st_fntbl) !! invoke_at syms = Some (wrapper c) ∧
  σ.(st_fntbl) !! get_at c = None ∧ σ.(st_fntbl) !! vector_at c = None.

Definition wrapped_methods {W Id} ptr syms c (fallback : positional W Id Id) :=
  caesium_participant ptr (method_entry ptr syms) (dispatch_import ptr c) fallback.

Lemma wrapper_storage c σ a l p hs :
  local_pair σ a l p poison_ptr hs ->
  frame_storage (wrapper c) [val_of_loc p] σ [a] [l] hs.
Proof.
  intros (Ha & Hl & H). split; first by constructor. split; first by constructor.
  inversion H as [|? mid ? ? ? ? ? ? Hone Hrest]; subst.
  exists mid. split; last done. econstructor; [exact Hone|constructor].
Qed.

Section Relay.
  Context {W Id Frame A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame callback.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable c : noargs_sites.
  Variable fallback : positional W Id Id.
  Local Notation launch := (method_entry ptr syms).
  Local Notation imports := (dispatch_import (W:=W) ptr c).
  Local Notation native := (wrapped_methods ptr syms c fallback).
  Local Notation m := (stack_semantics (mixed choose python native)).
  Local Notation relay := (method_body syms Relay).
  Local Notation object x := (address_of ptr x).
  Local Notation frame a b := (pair_frame relay a b).
  Local Notation ret a b := (returning (frame a b)).
  Local Notation thru := (proceeds_run choose python ptr launch imports (keep_c fallback)).

  Lemma relay_load (services : addr -> list val -> W -> option Id -> service Id -> W -> Prop)
      x σ a b hs (w : W) :
    pair_storage relay NULL_loc (object x) σ a b hs ->
    proceeds services w None (entry_code relay [a;b]) (entry_state σ hs)
      (plug (ret a b) (invoke_c (invoke_at syms) [object_value ptr x]))
      (entry_state σ hs).
  Proof.
    intros H. destruct (read_second relay _ _ _ _ _ _ eq_refl H) as [Hl Hb].
    refine (DoStep _ _ _ [] _ _ _ _ _ _ (relay_start syms a b (entry_state σ hs)) _).
    refine (read_in _ _ _ (call_argument (invoke_at syms) (ret a b))
      b (object x) 0 (entry_state σ hs) _ _ Hl Hb _).
    apply AtRest.
  Qed.

  Lemma relay_steps x σ a b hs (w : W) :
    pair_storage relay NULL_loc (object x) σ a b hs ->
    proceeds imports w None (entry_code relay [a;b]) (entry_state σ hs)
      (plug (ret a b) (invoke_c (invoke_at syms) [object_value ptr x]))
      (entry_state σ hs).
  Proof. apply relay_load. Qed.

  (* Construct a run from the Python call, supplying stack slots for
     each of the two C frames. The inner call may have changed both
     the Python world and the native heap, even when it raised. *)
  Theorem run_wrapped_relay f x w σ a b hs d l ht r u mid back τ :
    choose f [x] (w,σ) = NativeEntry Relay -> wrapper_link syms c σ ->
    pair_storage relay NULL_loc (object x) σ a b hs ->
    local_pair (entry_state σ hs) d l (object x) poison_ptr ht ->
    call m x [] (w,entry_state σ (initialized c ht l)) r (u,mid) ->
    released (wrapper_frame c d l) mid back -> released (frame a b) back τ ->
    call m f [x] (w,σ) r (u,τ).
  Proof.
    intros Hsel (Hfn & Hwrap & Hget & Hvector) Hpair Hlocals Hcall Hinner Houter.
    rewrite (call_selected m f [x] (w,σ) (NativeEntry Relay) Hsel).
    apply (run_pair choose python ptr launch imports (keep_c fallback) (relay_at syms)
      relay NULL_loc (object x) σ w r (u,τ) Hfn eq_refl eq_refl).
    exists a,b,hs. split; first done.
    apply (thru _ _ _ _ _ _ _ _ (relay_steps _ _ _ _ _ w Hpair)).
    have Hv : Forall2 has_layout_val [object_value ptr x] (f_args (wrapper c)).*2.
    { constructor; [apply val_of_loc_n_length|done]. }
    apply (enter_frame_run choose python ptr launch imports (keep_c fallback) (ret a b)
      (invoke_at syms) (wrapper c) [object_value ptr x] (entry_state σ hs) [d] [l] ht
      w None r (u,τ) Hwrap Hv (wrapper_storage c _ _ _ _ _ Hlocals)).
    apply (thru _ _ _ _ _ _ _ _ (wrapper_steps ptr c w (ret a b)
      _ (entry_state σ hs) _ _ _ Hget Hlocals)).
    apply (run_service choose python ptr launch imports (keep_c fallback)
      (return_to c d l (ret a b)) (vector_at c) _ (entry_state σ (initialized c ht l))
      _ _ _ _ _ _ Hvector (vector_effect ptr c w x)).
    exists r,(u,mid). split; first done.
    apply (run_reduction choose python ptr launch imports (keep_c fallback) (ret a b)
      _ _ _ _ u (pending r) _ _ (close_reduction _ (exit_value ptr r) _ _ Hinner)).
    by apply (run_closing choose python ptr launch imports (keep_c fallback) (frame a b) r back u).
  Qed.
End Relay.
