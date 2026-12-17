From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP StackWP ParticipantWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeWP NativeClosed NativeUnder.

Section Closed.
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

  (* One authoritative token follows every instruction in the concrete
     C call. The continuation receives the actual final heap, including
     the writes proved in the client WP. All callers remain suspended. *)
  Theorem wp_closed_in K e σ w err ks φ Φ :
    adequate (Λ:=c_lang) NotStuck e σ φ ->
    token ((w,σ),err) -∗
    (∀ v τ, ⌜φ v τ⌝ -∗ token ((w,τ),err) -∗ run (plug K (of_val v)) ks Φ) -∗
    run (plug K e) ks Φ.
  Proof.
    iIntros (Hsafe) "Ht Hk". iLöb as "IH" forall (e σ Hsafe).
    destruct (native_progress _ _ _ Hsafe) as [(v & -> & Hdone)|(q & τ & Hstep)].
    { by iApply ("Hk" with "[//] Ht"). }
    iApply (sequential_lift_later (stack_sequence p) δ _ ((w,σ),err) with "Ht").
    { do 2 eexists. eapply BodyStep.
      exists (Continue (Running (plug K q)) err). split; last done.
      apply Instruction. by apply under_step. }
    iNext. iIntros (c s Hnext) "Ht".
    apply executing_step in Hnext as (act & after & (op & Hmove & ->) & -> & ->).
    apply (internal_action ptr imports fallback _ _ _ _ _ _ _ _ (under_step K _ _ _ _ Hstep)) in Hmove
      as (q' & τ' & H' & -> & ->).
    destruct (under_step_inv K _ _ _ _ (outside_value _ _ _ _ Hstep) H') as (next & -> & Hred).
    iModIntro. by iApply ("IH" $! next τ' (native_after_step _ _ _ _ _ Hsafe Hred) with "Ht Hk").
  Qed.

  Corollary wp_closed_native e σ w err ks φ Φ :
    adequate (Λ:=c_lang) NotStuck e σ φ ->
    token ((w,σ),err) -∗
    (∀ v τ, ⌜φ v τ⌝ -∗ token ((w,τ),err) -∗ run (of_val v) ks Φ) -∗
    run e ks Φ.
  Proof. exact (wp_closed_in [] e σ w err ks φ Φ). Qed.

  Corollary wp_closed_return e σ w r ks (post : state -> Prop) Φ :
    adequate (Λ:=c_lang) NotStuck e σ (λ v τ, v = exit_value ptr r ∧ post τ) ->
    token ((w,σ),pending r) -∗
    (∀ τ, ⌜post τ⌝ -∗ token ((w,τ),pending r) -∗ wp (Returning r ks) Φ) -∗
    run e ks Φ.
  Proof.
    iIntros (Hsafe) "Ht Hk".
    iApply (wp_closed_native _ _ _ _ _ _ _ Hsafe with "Ht").
    iIntros (v τ [-> Hpost]) "Ht".
    iApply (wp_exit with "Ht"). by iApply "Hk".
  Qed.
End Closed.
