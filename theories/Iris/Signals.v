From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Signals.
From SnakeEyes.Iris Require Import Contract Effects.

Local Open Scope Z_scope.

Section Signals.
  Context {Σ : gFunctors} {W O E V : Type}.
  Variable model : signal_model W O E.
  Local Notation state := (signal_state W).
  Local Notation status := (api_result unit E).
  Variable runtime : state -> option E -> iProp Σ.
  Variable signum : V -> Z -> Prop.

  (* Queueing or consuming a signal preserves the exception indicator.
     In particular, a rejected signal number does not raise. *)
  Definition request_spec (api : binding Σ V Z) : iProp Σ :=
    (□ ∀ v n s err, ⌜signum v n⌝ -∗ runtime s err -∗
       run api v (λ z, ⌜z = code model n⌝ ∗
         ∃ after, ⌜request model n s after⌝ ∗ runtime after err))%I.

  Definition interrupt_spec (api : binding Σ unit unit) : iProp Σ :=
    (□ ∀ s err, runtime s err -∗
       run api tt (λ _, ∃ after, ⌜interrupt model s after⌝ ∗ runtime after err))%I.

  Definition occurred_spec (api : binding Σ unit bool) : iProp Σ :=
    (□ ∀ s err, runtime s err -∗
       run api tt (λ b, ⌜b = occurred model s⌝ ∗ runtime (consume model s) err))%I.

  Definition check_spec (api : binding Σ unit status) : iProp Σ :=
    (□ ∀ s, runtime s None -∗
       run_effect runtime api tt (check model) s (λ _ _, True))%I.

  Lemma run_invalid api v n s err :
    signum v n -> valid model n = false ->
    request_spec api -∗ runtime s err -∗
    run api v (λ z, ⌜z = -1⌝ ∗ runtime s err)%I.
  Proof.
    iIntros (Hv Hn) "#Hapi Hs".
    iApply (run_wand with "(Hapi [//] Hs)"). iIntros (z) "[-> H]".
    iDestruct "H" as (after Hrequest) "Hs".
    destruct (invalid _ _ _ _ Hn Hrequest) as [Hcode ->]. by iFrame.
  Qed.

  Definition consumed s err b : iProp Σ :=
    (⌜b = true⌝ ∗ ∃ mid, ⌜interrupt model s mid ∧
      requested (consume model mid) (sigint model) = false ∧
      tripped (consume model mid) = true⌝ ∗ runtime (consume model mid) err)%I.

  Lemma run_consume send take s err :
    eligible model (payload s) = true ->
    enabled (handler model (payload s) (sigint model)) = true ->
    interrupt_spec send -∗ occurred_spec take -∗ runtime s err -∗
    run send tt (λ _, run take tt (consumed s err)).
  Proof.
    iIntros (Heligible Hon) "#Hsend #Htake Hs".
    iApply (run_wand with "(Hsend Hs)"). iIntros (_) "H".
    iDestruct "H" as (mid Hmid) "Hs".
    iApply (run_wand with "(Htake Hs)"). iIntros (b) "[-> Hs]".
    destruct (interrupt_consumed _ _ _ Heligible Hon Hmid) as [Hbit Hpost].
    iSplit; first done. iExists mid. by iFrame.
  Qed.

  Lemma run_idle api s :
    gc_scheduled model (payload s) = false ->
    eligible model (payload s) = false \/ tripped s = false ->
    check_spec api -∗ runtime s None -∗
    run api tt (λ out, ⌜out = Returned tt⌝ ∗ runtime s None)%I.
  Proof.
    iIntros (Hgc Hquiet) "#Hapi Hs".
    iApply (run_wand with "(Hapi Hs)"). iIntros (out) "H".
    iDestruct "H" as (after Hcheck) "[_ Hs]".
    destruct (idle _ _ _ _ Hgc Hquiet Hcheck) as [-> ->]. by iFrame.
  Qed.

  Lemma run_stale api s :
    gc_scheduled model (payload s) = false ->
    eligible model (payload s) = true ->
    (forall n, requested s n = false) ->
    check_spec api -∗ runtime s None -∗
    run api tt (λ out, ⌜out = Returned tt⌝ ∗ runtime (global s false) None)%I.
  Proof.
    iIntros (Hgc Hactive Hnone) "#Hapi Hs".
    iApply (run_wand with "(Hapi Hs)"). iIntros (out) "H".
    iDestruct "H" as (after Hcheck) "[_ Hs]".
    destruct (stale _ _ _ _ Hgc Hactive Hnone Hcheck) as [-> ->]. by iFrame.
  Qed.

  Lemma run_delivery send poll s :
    interrupt_spec send -∗ check_spec poll -∗ runtime s None -∗
    run send tt (λ _, run_effect runtime poll tt (interrupt_check model) s
      (λ out after, ⌜match out with
        | Returned _ => True | Raised _ => tripped after = true end⌝)%I).
  Proof.
    iIntros "#Hsend #Hpoll Hs". iApply (run_wand with "(Hsend Hs)"). iIntros (_) "H".
    iDestruct "H" as (mid Hmid) "Hs".
    iApply (run_wand with "(Hpoll Hs)"). iIntros (out) "H".
    iDestruct "H" as (after Hcheck) "[_ Hs]".
    iExists after. iFrame. iSplit; first (iPureIntro; by exists mid).
    iPureIntro. destruct out; [done|by eapply rescheduled].
  Qed.
End Signals.
