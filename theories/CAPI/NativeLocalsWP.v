From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP StackWP ParticipantWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeActions NativeRuns
  NativeStart NativeReturn NativeWP NativeLocals.

(* WP over the common stack language. Each instruction, including an
   external call, advances the one authoritative machine token. *)
Section Calls.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation run e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_enter_frame K a fn vs σ w err ks Φ :
    σ.(st_fntbl) !! a = Some fn -> Forall2 has_layout_val vs fn.(f_args).*2 ->
    token ((w,σ),err) -∗
    (∀ args locals hs, ⌜frame_storage fn vs σ args locals hs⌝ -∗
      token ((w,entry_state σ hs),err) -∗ run (plug K (start (installed fn args locals))) ks Φ) -∗
    run (plug K (invoke_c a vs)) ks Φ.
  Proof.
    iIntros (Hfn Hv) "Ht H".
    iApply (wp_instruction_later choose python ptr launch imports fallback δ K
      _ _ _ _ _ _ _ _ (failure_step _ _ _ _ Hfn Hv) with "Ht").
    iNext. iIntros (q τ Hstep) "Ht".
    destruct (frame_inv _ _ _ _ _ _ Hfn Hstep)
      as [[-> ->]|(args & locals & hs & H & -> & ->)].
    - iModIntro. by iApply (wp_failed_in with "Ht").
    - iModIntro. by iApply ("H" $! args locals hs with "[//] Ht").
  Qed.

  Local Notation body e := (body_run p (inr (Running e))).

  Lemma enter_frame_run K a fn vs σ args locals hs w err out after :
    σ.(st_fntbl) !! a = Some fn -> Forall2 has_layout_val vs fn.(f_args).*2 ->
    frame_storage fn vs σ args locals hs ->
    body (plug K (start (installed fn args locals))) ((w,entry_state σ hs),err) out after ->
    body (plug K (invoke_c a vs)) ((w,σ),err) out after.
  Proof.
    intros Hfn Hv Hs Hrun.
    have H := frame_step _ _ _ _ _ _ _ Hfn Hv Hs.
    apply (run_instruction choose python ptr launch imports fallback K _ _ _ _ _ _ _ _ H).
    by eexists _,_; split; [exact H|].
  Qed.
End Calls.
