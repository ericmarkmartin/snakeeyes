From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception RetryOnce.
From SnakeEyes.Iris Require Import Contract Indicator Loan RetryCall.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  SequentialEmbedding SequentialRetry.

Section Interface.
  Context {W E : Type} `{!ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Variable release : E -> W -> W -> Prop.
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).

  (* Operational release is a single transition. It may expose the
     effects of reentrant cleanup, and every permitted successor must
     restore a usable runtime with a clear indicator. *)
  Definition clear_indicator : binding Σ unit unit.
  Proof.
    refine {| run := λ _ Φ, (∃ w err, token (w,err) ∗
      ⌜∃ t, clear_effect release err w t⌝ ∗
      ∀ t, ⌜clear_effect release err w t⌝ -∗ token (t,None) ==∗ Φ tt)%I |}.
    iIntros (_ Φ Ψ) "H Hk". iDestruct "H" as (w err) "(Ht & %Hen & Hstep)".
    iExists w, err. iFrame. iSplit; first done. iIntros (t Hrun) "Ht".
    iMod ("Hstep" with "[//] Ht") as "H". iModIntro. by iApply "Hk".
  Defined.

  Variable runtime : W -> option E -> iProp Σ.
  Definition supports_release :=
    (□ ∀ e w, runtime w (Some e) -∗ ⌜∃ t, release e w t⌝ ∗
      ∀ t, ⌜release e w t⌝ ==∗ runtime t None)%I.

  Theorem implements_clear :
    supports_release -∗ clear_spec (physical δ runtime) release clear_indicator.
  Proof.
    iIntros "#H !>" (w [e|]) "[Ht Hw]".
    - iDestruct ("H" with "Hw") as "[%Hen Hstep]". iExists w, (Some e).
      iFrame "Ht". iSplit; first done. iIntros (t Hrun) "Ht".
      iMod ("Hstep" with "[//]") as "Hw". iModIntro. iExists t. by iFrame.
    - iExists w, None. iFrame "Ht". iSplit; first by iPureIntro; exists w.
      iIntros (t ->) "Ht". iModIntro. iExists w. by iFrame.
  Qed.
End Interface.

Section Run.
  Context {T A S V : Type} `{!invGS Σ, !ghost_varG Σ S}.
  Variable inner : sequential T V S.
  Variable δ : gname.
  Variable start : A -> T.

  Definition sequential_entry : binding Σ A V.
  Proof.
    refine {| run := λ a, sequential_wp inner δ (start a) |}.
    intros a Φ Ψ. apply sequential_wand.
  Defined.
End Run.

Section Handler.
  Context {T A W V E : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable inner : sequential T (api_result V E) (W * option E).
  Variable δ : gname.
  Variable start : A -> T.
  Variable release : E -> W -> W -> Prop.
  Variable arg : A.
  Local Notation retry := (retry_sequence inner (start arg) release).
  Local Notation wp := (sequential_wp retry δ).

  (* Bind the second call without re-installing the first handler. *)
  Lemma wp_next_attempt Φ :
    sequential_wp inner δ (start arg) Φ -∗ wp (run_attempt inner false (start arg)) Φ.
  Proof.
    iIntros "H". iApply (sequential_bind inner retry _ δ _ Φ
      (attempt_context _ _ _ false)).
    iApply (sequential_wand with "H"). iIntros (out) "H". rewrite attempt_end.
    by iApply (sequential_done retry δ).
  Qed.

  Lemma wp_clear_attempt Φ :
    run (clear_indicator δ release) tt (λ _, sequential_wp inner δ (start arg) Φ) -∗
    wp ClearAttempt Φ.
  Proof.
    iIntros "H". iDestruct "H" as (w err) "(Ht & %Hen & Hstep)".
    iApply (sequential_lift retry δ _ (w,err) with "Ht").
    { destruct Hen as [u Hrun]. do 2 eexists. by apply StepClear. }
    iIntros (q τ Hmove) "Ht".
    change (retry_advance inner (start arg) release ClearAttempt (w,err) q τ) in Hmove.
    inversion Hmove; subst.
    iMod ("Hstep" with "[//] Ht") as "H". iModIntro. by iApply wp_next_attempt.
  Qed.

  (* This is the actual two-attempt interpreter, driven by the same
     retry binding as a native client of the call and clear APIs. *)
  Theorem wp_retry_call Φ :
    run (retry_call (sequential_entry inner δ start) (clear_indicator δ release)) arg Φ -∗
    wp (start_retry inner (start arg)) Φ.
  Proof.
    iIntros "H". iApply (sequential_bind inner retry _ δ _ Φ
      (attempt_context _ _ _ true)).
    iApply (sequential_wand with "H"). iIntros (out) "H". rewrite attempt_end.
    destruct out as [x|e].
    - by iApply (sequential_done retry δ).
    - by iApply wp_clear_attempt.
  Qed.
End Handler.

Section Contracts.
  Context {T A W V E : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable inner : sequential T (api_result V E) (W * option E).
  Variable δ : gname.
  Variable start : A -> T.
  Variable release : E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : V -> iProp Σ.
  Variable act : A -> effect W V E.
  Local Notation calls := (sequential_entry inner δ start).
  Local Notation shared := (physical δ runtime).

  Definition retry_program_entry : binding Σ A (api_result V E).
  Proof.
    refine {| run := λ a, sequential_wp (retry_sequence inner (start a) release) δ
      (start_retry inner (start a)) |}.
    intros a Φ Ψ. apply sequential_wand.
  Defined.

  Theorem implements_machine_retry :
    loan_operation shared input hold act calls -∗ supports_release release runtime -∗
    loan_operation shared input hold (λ a, retry_once (act a) release) retry_program_entry.
  Proof.
    iIntros "#Hcall #Hrelease".
    iPoseProof (implement_retry shared input hold act release calls (clear_indicator δ release)
      with "Hcall [Hrelease]") as "#Hretry".
    { by iApply implements_clear. }
    iIntros "!>" (a w) "Ha Hw". iApply (wp_retry_call inner δ start release a).
    by iApply ("Hretry" with "Ha Hw").
  Qed.
End Contracts.
