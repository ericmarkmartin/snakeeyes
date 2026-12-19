From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP StackWP ParticipantWP CallerWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeActions NativeClosed NativeCompletion.

Section Resolution.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : resolution (W * state) Id.
  Local Notation native := (native_with_resolver ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).

  (* The shared indicator remains clear until the C work finishes.
     Each instruction, including a possible allocation failure, is a
     step of this very machine. No caller can resume in between. *)
  Lemma wp_completion e σ w r ks (post : state -> Prop) Φ :
    adequate (Λ:=c_lang) NotStuck e σ (λ _ τ, post τ) ->
    token ((w,σ),None) -∗
    (∀ τ, ⌜post τ⌝ -∗ token ((w,τ),pending r) -∗ wp (Returning r ks) Φ) -∗
    wp (Executing (inr (Completing e r)) ks) Φ.
  Proof.
    iIntros (Hsafe) "Ht Hk". iLöb as "IH" forall (e σ Hsafe).
    destruct (native_progress _ _ _ Hsafe) as [(v & -> & Hdone)|(q & τ & Hstep)].
    { iApply (wp_native_step choose python native δ _ _ ((w,σ),None) with "Ht").
      { exists (Respond r),(w,σ). apply CompletionDone. }
      iIntros (op after Hmove) "Ht". inversion Hmove; subst.
      - match goal with H : c_step _ _ _ _ |- _ => apply outside_value in H; discriminate end.
      - iModIntro. by iApply ("Hk" with "[//] Ht"). }
    iApply (sequential_lift_later (stack_sequence p) δ _ ((w,σ),None) with "Ht").
    { do 2 eexists. eapply BodyStep.
      exists (Continue (Completing q r) None). split; last done. by apply CompletionStep. }
    iNext. iIntros (c s Hnext) "Ht".
    apply executing_step in Hnext as (act & after & (op & Hmove & ->) & -> & ->).
    inversion Hmove; subst; last by apply outside_value in Hstep.
    iModIntro. iApply ("IH" with "[%] Ht Hk"). by eapply native_after_step.
  Qed.

  Lemma wp_resolved_call f xs w σ r u ρ code (P : state -> Prop) post :
    choose f xs (w,σ) = OtherEntry ->
    (∀ plan after, fallback f xs (w,σ) plan after <->
       plan = (r,code) ∧ after = (u,ρ)) ->
    completion_safe code ρ P ->
    token ((w,σ),None) -∗
    (∀ τ, ⌜P τ⌝ -∗ post r (u,τ)) -∗
    run (stack_call p δ) (f,xs) (frame_reply δ post).
  Proof.
    iIntros (Hsel Hplan Hsafe) "Ht Hpost". iIntros (ks Φ) "Hk".
    iApply (wp_dispatch_one p δ _ _ (w,σ) with "Ht"). iIntros "Ht".
    cbn [mixed select begin_body]. rewrite Hsel.
    iApply (wp_native_step choose python native δ (Missing f xs) ks ((w,σ),None) with "Ht").
    { destruct code as [e|].
      - exists (Continue (Completing e r) None),(u,ρ). apply StartCompletion. by apply Hplan.
      - exists (Respond r),(u,ρ). apply Unavailable. by apply Hplan. }
    iIntros (op after Hmove) "Ht". inversion Hmove; subst;
      match goal with H : fallback _ _ _ _ _ |- _ => apply Hplan in H as [[= -> <-] ->] end.
    - iModIntro. iApply "Hk". iExists (u,ρ). iFrame. by iApply "Hpost".
    - iModIntro. iApply (wp_completion _ _ _ _ _ P _ Hsafe with "Ht").
      iIntros (τ Hτ) "Ht". iApply "Hk". iExists (u,τ). iFrame. by iApply "Hpost".
  Qed.
End Resolution.
