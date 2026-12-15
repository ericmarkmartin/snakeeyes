From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length
  Indexed Collections Sequence SequenceIterator ListConversion MappingOutput FastInput
  ConversionProgram ConversionDispatch HintExample ArrayResize ArrayDrainExample
  ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable.
From SnakeEyes.Runtime Require Import ConversionExample.
From SnakeEyes.Iris Require Import Contract Ownership Methods RootedOperation Publication
  Sequence GraphTransition RootExchange Realization ExchangeOperation ConversionProgram
  FastProgram MappingProgram HintExample ArrayClient ArrayEnd.
From SnakeEyes.Iris Require Import ConversionExample.

From SnakeEyes.Runtime Require Import KeyedTemporary.

Section Repeated.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Variable ops : sequence_ops world obj obj.
  Local Notation runtime := (account γ pool η kept).
  Local Notation hold := (root γ).
  Variable f : failure.
  Variable n : length_value maximum.
  Variable err : option obj.
  Local Notation first := (fast_answer base ops f n err).
  Local Notation profile := (fast_profile base ops f n err).
  Local Notation inert := (λ (_ : obj) (_ : option obj) (w : world), w).

  (* This release spends a root even though the external world does
     not change. The other root for the same identity is framed. *)
  Lemma release_one y w :
    hold y -∗ hold y -∗ runtime w None ==∗ hold y ∗ runtime w None.
  Proof.
    iIntros "Hy Hz Hw".
    iPoseProof (drop_ok γ pool η kept inert) as "#Hdrop".
    iPoseProof ("Hdrop" $! y None w with "Hy Hw") as "H".
    iMod (realize_drop γ pool η kept pool_live inert y _ with "H") as (u after ->) "Hw".
    by iFrame.
  Qed.

  Lemma computed x msg w :
    let r := first x msg w in
    effect_at (KeyedTemporary.twice profile (released inert) x msg) w r.1 r.2.
  Proof.
    intros r. apply (twice_at profile (released inert) x msg w r.1 r.2);
      first exact (ConversionExample.fast_at base ops f n err x msg w).
    by destruct r.1.
  Qed.

  Lemma execute x msg w :
    let r := first x msg w in
    hold x -∗ runtime w None ==∗
      hold x ∗ success_refs hold r.1 ∗ runtime r.2 (pending r.1).
  Proof.
    intros r. iIntros "Hx Hw".
    iMod (run_fast γ η base ops f n err x msg w with "Hx Hw") as "(Hx & Hanswer & Hw)".
    subst r. destruct (first x msg w) as [[y|e] after] eqn:Hfirst; last by iFrame.
    have Hcall := ConversionExample.fast_at base ops f n err x msg w.
    rewrite Hfirst in Hcall.
    have Hrun : fast profile x msg w (Returned y) after by apply Hcall.
    have Hstable := fast_stable profile x msg w y after Hrun.
    have Hnext := ConversionExample.fast_at base ops f n err y msg after.
    have Hagain : first y msg after = (Returned y,after).
    { destruct (first y msg after) as [out last].
      have Hstep : fast profile y msg after out last by apply Hnext.
      by apply Hstable in Hstep as [-> ->]. }
    iMod (run_fast γ η base ops f n err y msg after with "Hanswer Hw") as "H".
    iEval (rewrite Hagain) in "H". iDestruct "H" as "(Hy & Hz & Hw)".
    iFrame "Hx". by iApply (release_one with "Hy Hz Hw").
  Qed.

  Lemma protocol_result x msg w :
    hold x -∗ runtime w None ==∗ ∃ out after,
      ⌜effect_at (KeyedTemporary.twice profile (released inert) x msg) w out after⌝ ∗
      hold x ∗ success_refs hold out ∗ runtime after (pending out).
  Proof.
    iIntros "Hx Hw". iMod (execute x msg w with "Hx Hw") as "H".
    iModIntro. iExists (first x msg w).1,(first x msg w).2. iFrame.
    iPureIntro. apply computed.
  Qed.
End Repeated.
