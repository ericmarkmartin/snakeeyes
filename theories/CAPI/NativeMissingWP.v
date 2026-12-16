From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine.

(* An unresolved call may be rejected by the native fallback. The
   fallback defines the abstract outcome, including any world update.
   No instruction in this case changes the C heap. *)
Section Calls.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional W Id Id.
  Local Notation native := (caesium_participant ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).

  Lemma wp_missing_call f xs w σ r u post :
    choose f xs (w,σ) = OtherEntry ->
    (∀ out after, fallback f xs w out after <-> out = r ∧ after = u) ->
    token ((w,σ),None) -∗ post r (u,σ) -∗
    run (stack_call p δ) (f,xs) (frame_reply δ post).
  Proof.
    iIntros (Hsel Hfallback) "Ht Hpost". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ (w,σ) with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    iApply (wp_native_step choose python native δ (Missing f xs) ks ((w,σ),None) with "Ht").
    { exists (Respond r),(u,σ). apply Unavailable. by apply Hfallback. }
    iIntros (op after Hmove) "Ht".
    inversion Hmove; subst.
    match goal with H : fallback _ _ _ _ _ |- _ => apply Hfallback in H as [-> ->] end.
    iModIntro. iApply "Hk". iExists (u,σ). by iFrame.
  Qed.
End Calls.
