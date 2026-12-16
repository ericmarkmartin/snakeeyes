From Stdlib Require Import ssreflect.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram SequenceStorage GraphCollection GraphCollectionAPI
  GraphList GraphListEdit SignedScript AppendLength FallibleAppend.
From SnakeEyes.Iris Require Import Contract Effects AppendLength.

Section Service.
  Context `{Countable Id} {Σ : gFunctors} {Handle : Type}.
  Local Notation state := (queue_state Id).
  Variable active : state -> option Id -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Variable failure : state -> Id -> Prop.
  Variable first : binding Σ Handle (api_result unit Id).
  Local Notation call := (list_call active receiver).
  Local Notation put := (FallibleAppend.append failure).

  (* Any implementation of the deterministic budget profile also
     satisfies the weaker contract when its memory error is allowed. *)
  Lemma from_budget cfg (profile : edit_profile cfg) :
    (forall w, failure w (memory cfg)) ->
    call (λ x, related (AppendLength.append cfg profile x)) first -∗ call put first.
  Proof.
    intros Hmemory. iIntros "#H !>" (p x w Hyes) "Hp Hw".
    iPoseProof ("H" $! p x w with "[//] Hp Hw") as "Hcall".
    rewrite /SignedScript.available in Hyes.
    destruct (target w x) as [[h xs]|] eqn:Ht; last discriminate.
    iApply (run_wand first with "Hcall"). iIntros (r) "Hrun".
    iDestruct "Hrun" as (after Hrun) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. exact (budget_refines failure cfg profile w x h xs _ _
      (proj1 (target_exact _ _ _ _) Ht) (Hmemory w) Hrun).
  Qed.

  Lemma answer {A} (value : A) :
    call put first -∗ call (FallibleAppend.respond failure value)
      (chain_binding first (pure_binding (λ _, value))).
  Proof.
    iIntros "#H !>" (p x w Hyes) "Hp Hw".
    iApply (run_chain active first _ p (put x) (λ _, succeed value) w (λ _ _, receiver p x)
      with "(H [//] Hp Hw) []").
    - by iIntros (e after _) "Hp".
    - iIntros (a after _) "Hp Hw". by iApply (run_succeed with "Hw Hp").
  Qed.

  (* Keep the complete receiver loan on either exit, even when both
     arguments of the nested append call denote that same object. *)
  Lemma call_at {A} (value : A) entry p x w h xs :
    row w x h xs ->
    call (FallibleAppend.respond failure value) entry -∗ receiver p x -∗ active w None -∗
    run entry p (λ out, ∃ after, ⌜reply failure value w x h xs out after⌝ ∗
      receiver p x ∗ active after (pending out))%I.
  Proof.
    iIntros (Hrow) "#H Hp Hw".
    have Hyes : SignedScript.available w x = true
      by rewrite /SignedScript.available (proj2 (target_exact _ _ _ _) Hrow).
    iPoseProof ("H" $! p x w with "[//] Hp Hw") as "Hcall".
    iApply (run_wand entry with "Hcall"). iIntros (r) "Hrun".
    iDestruct "Hrun" as (after Hrun) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. by apply (response_exact _ _ _ _ _ _ _ _ Hrow).
  Qed.
End Service.
