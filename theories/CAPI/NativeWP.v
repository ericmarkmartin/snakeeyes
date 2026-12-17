From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP StackWP ParticipantWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeActions NativeRuns.

(* WP over the common stack language. Each instruction, including an
   external call, advances the one authoritative machine token. *)
Section Instructions.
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
  Local Notation step := (wp_native_step choose python native δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_instruction_later K e σ q τ w err ks Φ :
    runtime_step e σ [] q τ [] ->
    token ((w,σ),err) -∗
    ▷ (∀ u t, ⌜runtime_step e σ [] u t []⌝ -∗
       token ((w,t),err) ==∗ run (plug K u) ks Φ) -∗
    run (plug K e) ks Φ.
  Proof.
    iIntros (Hstep) "Ht H".
    have Hprim := under_context K e σ q τ Hstep.
    iApply (sequential_lift_later (stack_sequence p) δ _ ((w,σ),err) with "Ht").
    { do 2 eexists. eapply BodyStep.
      exists (Continue (Running (plug K q)) err). split; last done. by apply Instruction. }
    iNext. iIntros (c s Hnext) "Ht".
    apply executing_step in Hnext as (act & after & (op & Hmove & ->) & -> & ->).
    apply (internal_action ptr imports fallback _ _ _ _ _ _ _ _ Hprim) in Hmove
      as (v & t & Hred & -> & ->).
    destruct (focus_step K e σ v t ltac:(by exists σ,q,τ) Hred) as (u & -> & Hu).
    by iApply ("H" $! u t with "[//] Ht").
  Qed.

  Lemma wp_reduction K e σ q τ w err ks Φ :
    reduces e σ q τ ->
    token ((w,σ),err) -∗
    (token ((w,τ),err) -∗ run (plug K q) ks Φ) -∗
    run (plug K e) ks Φ.
  Proof.
    iIntros (Hred) "Ht H".
    iApply (wp_instruction_later K e σ q τ with "Ht"); first by apply Hred.
    iNext. iIntros (u t Hstep) "Ht". apply Hred in Hstep as [-> ->].
    iModIntro. by iApply "H".
  Qed.

  Lemma wp_failed_in K σ w err ks Φ :
    token ((w,σ),err) -∗ run (plug K AllocFailed) ks Φ.
  Proof.
    iIntros "Ht". iLöb as "IH".
    iApply (wp_instruction_later K _ _ _ _ _ _ _ _ (AllocFailedStep σ) with "Ht").
    iNext. iIntros (q t Hstep) "Ht". inversion Hstep; subst.
    - match goal with H : to_rtexpr ?x = AllocFailed |- _ => destruct x; discriminate end.
    - iModIntro. by iApply "IH".
  Qed.

  Lemma wp_failed σ w err ks Φ :
    token ((w,σ),err) -∗ run AllocFailed ks Φ.
  Proof. exact (wp_failed_in [] σ w err ks Φ). Qed.

  Lemma wp_import K a vs σ w err s u ks Φ :
    σ.(st_fntbl) !! a = None -> serves imports a vs w err s u ->
    token ((w,σ),err) -∗
    (token ((u,σ),indicator (service_command K s)) ==∗
      wp (transfer (map_command inr inr (service_command K s)) ks) Φ) -∗
    run (plug K (invoke_c a vs)) ks Φ.
  Proof.
    iIntros (Haddr Hservice) "Ht H".
    iApply (step _ _ ((w,σ),err) with "Ht").
    { exists (service_command K s),(u,σ).
      apply (imported_action ptr imports fallback _ _ _ _ _ _ _ _ Haddr).
      exists s,u. split; last done. by apply Hservice. }
    iIntros (act after Hmove) "Ht".
    apply (imported_action ptr imports fallback _ _ _ _ _ _ _ _ Haddr) in Hmove
      as (op & v & H & -> & ->).
    apply Hservice in H as [-> ->]. by iApply "H".
  Qed.

  Lemma wp_exit r σ w ks Φ :
    token ((w,σ),pending r) -∗
    (token ((w,σ),pending r) -∗ wp (Returning r ks) Φ) -∗
    run (of_val (exit_value ptr r)) ks Φ.
  Proof.
    iIntros "Ht H". iApply (step _ _ ((w,σ),pending r) with "Ht").
    { do 2 eexists. apply Exit. }
    iIntros (act after Hmove) "Ht".
    apply (returned_action ptr imports fallback) in Hmove as [-> ->].
    iModIntro. by iApply "H".
  Qed.
End Instructions.
