From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing RootRelease.
From SnakeEyes.Iris Require Import Contract Ownership Collection Tracing
  CountedGraph CountedTransition GraphIndicator RegisteredReply RegisteredSweep
  RegisteredProbe Realization.

(* An earlier sweep has returned the retained record facts and the
   retirement facts of its complement. After removing roots, a further
   sweep returns exactly the partition for the final root set. *)
Section Release.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable h : object_heap Id.
  Local Notation facts g := (group_facts γ (records g)).
  Local Notation state g := (registered (S:=S) γ g η).

  Definition observed rs err (s : S) :=
    let final := with_indicator rs err in
    let g := sweep h final in
    (facts g ∗ state g (s,rs) err ∗ retired_facts γ (candidates h final))%I.

  Lemma collect rs err s :
    facts h -∗ state h (s,rs) err ==∗ observed rs err s.
  Proof. exact (sweep_counted γ η h s rs err). Qed.

  Variable first : gmultiset Id.
  Local Notation mid := (sweep h first).
  Local Notation earlier := (candidates h first).

  Theorem collect_again rs err s :
    let final := with_indicator rs err in
    heap_closed h -> rooted h first -> (∀ x,x ∈ final -> x ∈ first) ->
    retired_facts γ earlier -∗ facts mid -∗ state mid (s,rs) err ==∗
    observed rs err s ∗ retired_facts γ (candidates mid final).
  Proof.
    iIntros (final Hclosed Hroots Hkeep) "Hold Hfacts Hw".
    iMod (sweep_counted γ η mid s rs err with "Hfacts Hw") as "(Hfacts & Hw & #Hnew)".
    iEval (rewrite (RootRelease.compose h first final Hclosed Hroots Hkeep)) in "Hfacts Hw".
    iModIntro. iSplitL; last done.
    rewrite /observed (RootRelease.partition h first final Hclosed Hroots Hkeep)
      /retired_facts big_sepM_union; last by apply RootRelease.disjoint.
    iFrame. done.
  Qed.

  (* Reading a pending exception after collection sees the original
     class. No class-field assumption is needed for unreachable data. *)
  Theorem inspect rs err s :
    observed rs err s -∗
    run (RegisteredProbe.entry γ η) tt (λ result,
      ⌜result = option_map (pending_class h) err⌝ ∗ observed rs err s)%I.
  Proof.
    iIntros "(Hfacts & Hw & Hdead)".
    set g := sweep h (with_indicator rs err).
    iDestruct (CountedTransition.pending_live with "Hw") as %Hlive.
    have Heq : option_map (pending_class g) err = option_map (pending_class h) err.
    { destruct err as [e|]; last done. destruct Hlive as (d & Hd).
      have Hold := proj1 (proj1 (sweep_record _ _ _ _) Hd).
      by rewrite /= /pending_class Hd Hold. }
    iPoseProof (RegisteredProbe.implement (S:=S) γ η g) as "#Hentry".
    iApply (run_wand (RegisteredProbe.entry γ η) with "(Hentry Hw)").
    iIntros (result) "[%Hresult Hw]". iSplit; first by rewrite -Heq.
    by iFrame.
  Qed.
End Release.
