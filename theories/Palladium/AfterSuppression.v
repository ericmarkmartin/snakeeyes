From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Lockstep SequentialWP SequentialRuns SequentialFollow
  FollowBinding Phases PhaseWP PhaseRuns ManagerJobs.

(* The second block is reachable only when the first block's pending
   transfer has been suppressed. The tag records whether the machine
   consumed its second input. *)
Definition on_suppression {T A E} (start : T) (out : api_result (completion A) E)
    : bool * api_result (completion A) E + T :=
  match out with Returned Suppressed => inr start | _ => inl (false,out) end.
Definition from_second {A E} (_ : api_result (completion A) E) (out : api_result (completion A) E) :=
  (true,out).

Section Control.
  Context {A E State : Type}.
  Local Notation result := (api_result (completion A) E).
  Variable first second : sequential_job State result.
  Local Notation one := (job_machine first).
  Local Notation two := (job_machine second).
  Local Notation choice := (on_suppression (job_start second)).
  Definition after_suppression :=
    Job (follow_sequence one two choice from_second)
      (use_first one two choice from_second (job_start first)).

  Lemma after_suppression_run σ more out τ :
    job_finishes after_suppression σ (more,out) τ <->
      if more then ∃ mid, job_finishes first σ (Returned Suppressed) mid ∧
                            job_finishes second mid out τ
      else out ≠ Returned Suppressed ∧ job_finishes first σ out τ.
  Proof.
    split.
    - intros [n Hrun]. apply follow_cost in Hrun as
        ([[a|]|e] & mid & k & l & _ & Hfirst & Hsecond).
      + destruct Hsecond as (_ & [= <- <-] & ->). split; first discriminate. by exists k.
      + destruct Hsecond as (v & Hlast & [= <- <-]).
        exists mid. split; [by exists k|by exists l].
      + destruct Hsecond as (_ & [= <- <-] & ->). split; first discriminate. by exists k.
    - destruct more.
      + intros (mid & [k Hfirst] & [l Hlast]). exists (k+l).
        apply follow_cost. exists (Returned Suppressed),mid,k,l.
        split; first done. split; first done. by exists out.
      + intros [Hneq [k Hfirst]]. exists (k + 0). apply follow_cost.
        exists out,τ,k,0. split; first done. split; first done. by destruct out as [[a|]|e].
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.

  Lemma wp_after_suppression Φ :
    job_wp δ first (λ out,
      match out with
      | Returned Suppressed => job_wp δ second (λ r, Φ (true,r))
      | _ => Φ (false,out)
      end) -∗
    job_wp δ after_suppression Φ.
  Proof.
    iIntros "H". iApply (wp_follow one two choice from_second δ (job_start first) Φ).
    iApply (sequential_wand _ _ _ with "H"). by iIntros ([[a|]|e]) "H".
  Qed.
End Control.

Section Trace.
  Context {W A E : Type}.
  Local Notation result := (api_result (completion A) E).
  Variable left right : effect W (completion A) E.
  Definition suppression_trace w (r : bool * result) u :=
    if r.1 then ∃ mid, left w (Returned Suppressed) mid ∧ right mid r.2 u
    else r.2 ≠ Returned Suppressed ∧ left w r.2 u.

  (* A second call must use the post-cleanup world, including every
     mutation of the first call. Suppression clears the indicator. *)
  Theorem after_suppression_effect first second w :
    job_effect first w None (left w) pending ->
    (∀ mid, job_effect second mid None (right mid) pending) ->
    job_effect (after_suppression first second) w None
      (suppression_trace w) (λ r, pending r.2).
  Proof.
    intros Hleft Hright [more out] τ. rewrite after_suppression_run.
    unfold suppression_trace. destruct more; cbn [fst snd].
    - split.
      + intros (mid & Hl & Hr). apply Hleft in Hl as (v & H1 & ->).
        apply (Hright v) in Hr as (u & H2 & ->).
        exists u. split; last done. by exists v.
      + intros (u & (v & H1 & H2) & ->). exists (v,None). split.
        * apply Hleft. by exists v.
        * apply Hright. by exists u.
    - rewrite Hleft. naive_solver.
  Qed.
End Trace.
