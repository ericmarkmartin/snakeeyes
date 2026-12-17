From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants
  CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeRead NativeStart NativePair NativeReturn.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions.

Section Callbacks.
  Context {W Id Frame A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame callback.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W -> W.
  Variable fallback : positional W Id Id.
  Local Notation launch := (method_entry ptr syms).
  Local Notation imports := (method_import ptr syms retain).
  Local Notation native := (methods ptr syms retain fallback).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation run e := (body_run p (inr (Running e))).
  Local Notation echo := (method_body syms Echo).
  Local Notation relay := (method_body syms Relay).
  Local Notation slots fn x σ := (pair_storage fn NULL_loc (address_of ptr x) σ).
  Local Notation reduce := (run_reduction choose python ptr launch imports (keep_c fallback) []).
  Local Notation load := (run_load_pointer choose python ptr launch imports (keep_c fallback)).
  Local Notation service_run := (run_service choose python ptr launch imports (keep_c fallback)).
  Local Notation ret := (run_closing choose python ptr launch imports (keep_c fallback)).

  Lemma run_method_at key f x σ w out after :
    σ.(st_fntbl) !! method_address syms key = Some (method_body syms key) ->
    enter m (NativeEntry key) f [x] (w,σ) out after <->
    ∃ a b hs, slots (method_body syms key) x σ a b hs ∧
      run (entry_code (method_body syms key) [a;b]) ((w,entry_state σ hs),None) out after.
  Proof.
    intros Hfn. apply (run_pair choose python ptr launch imports (keep_c fallback)
      (method_address syms key) (method_body syms key) NULL_loc (address_of ptr x)
      σ w out after Hfn); by destruct key.
  Qed.

  Lemma run_method key f x σ w out after :
    linked syms σ ->
    enter m (NativeEntry key) f [x] (w,σ) out after <->
    ∃ a b hs, slots (method_body syms key) x σ a b hs ∧
      run (entry_code (method_body syms key) [a;b]) ((w,entry_state σ hs),None) out after.
  Proof. intros [Hfn _]. by apply run_method_at. Qed.

  (* The echo body reads the parameter, retains the argument in the
     runtime, reloads it, returns it, and deallocates both C slots. *)
  Lemma run_echo_body x σ a b hs w out u τ :
    σ.(st_fntbl) !! increment_at syms = None ->
    slots echo x σ a b hs ->
    run (entry_code echo [a;b]) ((w,entry_state σ hs),None) out (u,τ) <->
      out = Returned x ∧ u = retain x w ∧ released (pair_frame echo a b) (entry_state σ hs) τ.
  Proof.
    intros Haddr Hslots.
    destruct (read_second echo _ _ _ _ _ _ eq_refl Hslots) as [Hl Hb].
    pose (rf := pair_frame echo a b). pose (s := entry_state σ hs).
    rewrite (reduce _ _ _ _ w None out (u,τ) (echo_start syms a b s)).
    rewrite (load _ _ _ _ s _ _ _ _ Hl Hb) argument_value.
    rewrite (service_run _ _ _ s _ _ _ _ _ _ Haddr (retain_effect ptr syms retain x w)).
    rewrite (reduce _ _ _ _ _ _ _ _ (echo_reload syms a b s)).
    rewrite (load _ _ _ _ s _ _ _ _ Hl Hb).
    exact (ret rf (Returned x) s (retain x w) out u τ).
  Qed.

  Lemma run_relay_body x σ a b hs w out u τ :
    σ.(st_fntbl) !! invoke_at syms = None ->
    slots relay x σ a b hs ->
    run (entry_code relay [a;b]) ((w,entry_state σ hs),None) out (u,τ) <->
      ∃ mid, call m x [] (w,entry_state σ hs) out (u,mid) ∧
        released (pair_frame relay a b) mid τ.
  Proof.
    intros Haddr Hslots.
    destruct (read_second relay _ _ _ _ _ _ eq_refl Hslots) as [Hl Hb].
    pose (rf := pair_frame relay a b). pose (s := entry_state σ hs).
    rewrite (reduce _ _ _ _ w None out (u,τ) (relay_start syms a b s)).
    rewrite (load _ _ _ _ s _ _ _ _ Hl Hb) argument_value.
    rewrite (service_run _ _ _ s _ _ _ _ _ _ Haddr (invoke_effect ptr syms retain x w)).
    split.
    - intros (r & [v mid] & Hrun & Hret).
      apply (ret rf r mid v out u τ) in Hret as [-> [-> H]].
      by exists mid.
    - intros (mid & Hrun & H). exists out,(u,mid). split; first done.
      by apply (ret rf out mid u out u τ).
  Qed.
End Callbacks.
