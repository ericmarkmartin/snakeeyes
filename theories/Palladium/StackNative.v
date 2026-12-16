From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants NativeStack.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding ExpressionBoundary
  StackWP ParticipantWP StackLink.

Section Stack.
  Context {W Id E Frame A B : Type}.
  Variable m : call_semantics W Id E Frame callback.
  Variable python : participant W Id E Frame A B.
  Variable fallback : positional W Id E.
  Local Notation native := (callbacks fallback).
  Local Notation p := (mixed (resolve m) python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).
  Local Notation entry := (stack_call p δ).
  Local Notation linked := (call_spec m shared hold entry).
  Local Notation body k := (body_spec m shared hold k (stack_body p δ k)).
  Local Notation wp := (stack_wp p δ).
  Local Notation step := (wp_native_step (resolve m) python native δ).
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).

  Definition copy_reference :=
    (□ ∀ x w, hold x -∗ runtime w None ==∗ hold x ∗ hold x ∗ runtime w None)%I.

  Theorem stack_echo :
    unary_entry m (NativeEntry Echo) succeed ->
    copy_reference -∗ body (NativeEntry Echo).
  Proof.
    iIntros (Hentry) "#Hcopy !>". iIntros (f xs w Hk) "Hf Hxs [Ht Hr]".
    destruct (Hentry f xs w Hk) as (x & -> & Haction).
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hxs".
    iIntros (ks Φ) "Hreturn".
    iApply (step (EchoBody x) ks (w,None) with "Ht").
    { do 2 eexists. apply EchoStep. }
    iIntros (act after Hmove) "Ht".
    change (step_callback fallback (EchoBody x) (w,None) act after) in Hmove.
    inversion Hmove; subst. iMod ("Hcopy" with "Hxs Hr") as "(Hx & Hy & Hr)".
    iModIntro. iApply "Hreturn". iExists after. iSplit; first by iPureIntro; apply Haction.
    rewrite /positional_refs big_sepL_singleton. by iFrame.
  Qed.

  Lemma wp_forward ks out w Φ :
    token (w,pending out) -∗
    (token (w,pending out) -∗ wp (Returning out ks) Φ) -∗
    wp (Returning out (inr tt :: ks)) Φ.
  Proof.
    iIntros "Ht H". iApply (wp_resume p δ _ _ w with "Ht"). iIntros "Ht".
    iApply (step (ForwardExit out) ks (w,pending out) with "Ht").
    { do 2 eexists. apply ForwardStep. }
    iIntros (act after Hmove) "Ht".
    change (step_callback fallback (ForwardExit out) (w,pending out) act after) in Hmove.
    inversion Hmove; subst. iModIntro. by iApply "H".
  Qed.

  (* The call to x() uses the same stack and the actual suspended
     continuation, even when the callback throws after mutating w. *)
  Theorem stack_relay :
    unary_entry m (NativeEntry Relay) (relay m) ->
    linked -∗ body (NativeEntry Relay).
  Proof.
    iIntros (Hentry) "#Hlink !>". iIntros (f xs w Hk) "Hf Hxs [Ht Hr]".
    destruct (Hentry f xs w Hk) as (x & -> & Haction).
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hxs".
    iIntros (ks Φ) "Hreturn".
    iApply (step (RelayBody x) ks (w,None) with "Ht").
    { do 2 eexists. apply RelayStep. }
    iIntros (act after Hmove) "Ht".
    change (step_callback fallback (RelayBody x) (w,None) act after) in Hmove.
    inversion Hmove; subst. iModIntro.
    iPoseProof ("Hlink" $! x [] after with "Hxs [] [$Ht $Hr]") as "Hcall".
    { by rewrite /positional_refs big_sepL_nil. }
    iApply ("Hcall" $! (inr tt :: ks) Φ).
    iIntros (out) "H". iDestruct "H" as (last Hrun) "((Hx & _ & Hout) & Ht & Hr)".
    iApply (wp_forward ks out last with "Ht"). iIntros "Ht".
    iApply "Hreturn". iExists last. iSplit; first by iPureIntro; apply Haction.
    rewrite /positional_refs big_sepL_singleton. by iFrame.
  Qed.

  (* External entries have a concrete operational transition, which
     the supplied contract must cover for every successor. *)
  Definition external_entry :=
    operation_entry (λ a : Id * list Id, fallback a.1 a.2) δ.

  Lemma stack_external :
    body_spec m shared hold OtherEntry external_entry -∗ body OtherEntry.
  Proof.
    iIntros "#Hext !>" (f xs w Hk) "Hf Hxs Hr".
    iDestruct ("Hext" $! f xs w with "[//] Hf Hxs Hr") as (u) "(Ht & %Hen & Hnext)".
    iIntros (ks Φ) "Hreturn".
    iApply (step (ExternalBody f xs) ks (u,None) with "Ht").
    { destruct Hen as (out & after & Hr). do 2 eexists. by apply ExternalStep. }
    iIntros (act after Hmove) "Ht".
    change (step_callback fallback (ExternalBody f xs) (u,None) act after) in Hmove.
    inversion Hmove; subst. iMod ("Hnext" with "[//] Ht") as "H".
    iModIntro. by iApply "Hreturn".
  Qed.

  Theorem link_native_stack :
    unary_entry m (NativeEntry Echo) succeed ->
    unary_entry m (NativeEntry Relay) (relay m) ->
    copy_reference -∗
    (□ ∀ frame, linked -∗ body (PythonFrame frame)) -∗
    body_spec m shared hold OtherEntry external_entry -∗ linked.
  Proof.
    iIntros (Hecho Hrelay) "#Hcopy #Hpython #Hother".
    iApply (link_stack p δ m runtime hold); first done.
    iIntros "!>" ([frame|[|]|]) "#Hlink".
    - by iApply "Hpython".
    - by iApply (stack_echo with "Hcopy").
    - by iApply (stack_relay with "Hlink").
    - by iApply (stack_external with "Hother").
  Qed.
End Stack.
