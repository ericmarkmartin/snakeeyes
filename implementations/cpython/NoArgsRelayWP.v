From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeReturn
  NativeLocals NativeSteps NativeInitialize NativeLocalsWP NativeWP NativePairWP.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackInstructions RelayWP.
From SnakeEyes.CPython Require Import NoArgsSteps NoArgsRelay.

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
  Local Notation p := (mixed choose python native).
  Local Notation relay := (method_body syms Relay).
  Local Notation object x := (address_of ptr x).
  Local Notation frame a b := (pair_frame relay a b).
  Local Notation ret a b := (returning (frame a b)).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation thru := (wp_proceeds choose python ptr launch imports (keep_c fallback) δ).
  Local Notation entry := (stack_call p δ).

  (* On reentry the suspended context holds two C return statements.
     Resume each in turn with the same pointer and exception indicator. *)
  Theorem wp_wrapped_relay f x w σ post :
    choose f [x] (w,σ) = NativeEntry Relay -> wrapper_link syms c σ ->
    token ((w,σ),None) -∗
    (∀ a b hs d l ht, ⌜pair_storage relay NULL_loc (object x) σ a b hs⌝ -∗
       ⌜local_pair (entry_state σ hs) d l (object x) (val_of_loc (thread_ptr c)) ht⌝ -∗
       token ((w,entry_state σ ht),None) -∗
       run entry (x,[]) (frame_reply δ (via_frame (wrapper_frame c d l)
         (via_frame (frame a b) post)))) -∗
    run entry (f,[x]) (frame_reply δ post).
  Proof.
    iIntros (Hsel (Hfn & Hwrap & Hget & Hvector)) "Ht Hcall". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ (w,σ) with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    iApply (wp_enter_pair choose python ptr launch imports (keep_c fallback) δ (relay_at syms)
      relay NULL_loc (object x) σ w ks Φ Hfn eq_refl eq_refl with "Ht").
    iIntros (a b hs Hpair) "Ht".
    iApply (thru _ _ _ _ _ _ _ _ (relay_steps ptr syms c x σ a b hs w Hpair) with "Ht").
    iIntros "Ht".
    have Hv : Forall2 has_layout_val [object_value ptr x] (f_args (wrapper c)).*2.
    { constructor; [apply val_of_loc_n_length|done]. }
    iApply (wp_enter_frame choose python ptr launch imports (keep_c fallback) δ (ret a b)
      (invoke_at syms) (wrapper c) [object_value ptr x] (entry_state σ hs)
      _ _ _ _ Hwrap Hv with "Ht").
    iIntros (args locals ht Hstorage) "Ht".
    destruct (local_frame (wrapper c) (entry_state σ hs) args locals (object x) ht eq_refl eq_refl Hstorage)
      as (d & l & -> & -> & Hlocal).
    iApply (thru _ _ _ _ _ _ _ _ (wrapper_steps ptr c w (ret a b)
      _ (entry_state σ hs) _ _ _ Hget Hlocal) with "Ht").
    iIntros "Ht".
    iApply (wp_import choose python ptr launch imports (keep_c fallback) δ (return_to c d l (ret a b))
      (vector_at c) _ (entry_state σ (initialized c ht l))
      _ _ _ _ _ _ Hvector (vector_effect ptr c w x) with "Ht").
    iIntros "Ht". iModIntro.
    pose proof (local_written _ _ _ _ (thread_ptr c) _ Hlocal) as Hw.
    iPoseProof ("Hcall" $! a b hs d l (initialized c ht l) with "[//] [//] Ht") as "Hgo".
    iApply "Hgo". iIntros (r) "H". iDestruct "H" as ([u mid]) "[Ht H]".
    iDestruct "H" as (back Hinner) "H". iDestruct "H" as (τ Houter) "Hpost".
    iApply (wp_resume p δ _ _ (u,mid) with "Ht"). iIntros "Ht".
    iApply (wp_reduction choose python ptr launch imports (keep_c fallback) δ (ret a b)
      _ _ _ _ u (pending r) _ _ (close_reduction _ (exit_value ptr r) _ _ Hinner) with "Ht").
    iIntros "Ht".
    iApply (wp_free_frame choose python ptr launch imports (keep_c fallback) δ (frame a b)
      r back τ u _ _ Houter with "Ht").
    iIntros "Ht". iApply "Hk". iExists (u,τ). by iFrame.
  Qed.
End Relay.
