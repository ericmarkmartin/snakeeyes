From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  Length SequenceIterator ArrayResize HintExample ArrayDrainExample ArrayClient ArrayEnd ArraySource.
From SnakeEyes.Iris Require Import Contract Methods Ownership RootedOperation ObjectCall
  Publication Realization RealizeEffects RealizeOwned GraphTransition RootExchange
  SequenceIteratorLink PoolCall HintExample ArrayClient ArrayEnd Collections.

(* A known receiver type refines the general collection contract.
   Publication recovers the same receiver and the source invariant on
   either exit, allowing a subsequent operation to use that knowledge. *)
Section Binding.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Local Notation account := (RootExchange.account γ pool η kept).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation worker := (ArrayClient.entry γ η).
  Local Notation action f n k := (collect_call (profile base f n) (sequence_op k)).

  Definition runtime w err := (⌜safe w⌝ ∗ account w err)%I.
  Definition source h x := (loan h x ∗ ⌜x = Source⌝)%I.
  Definition raw f n k := publish_binding (worker f n k) publish_logical.
  Definition entry f n k := owned_binding (E:=obj) (@eq (option obj)) loan (raw f n k).

  Lemma realize f n k : realizable (entry f n k).
  Proof. apply realize_owned. exact (realization γ η f n k). Qed.

  Lemma implementation f n k :
    ⊢ collect_spec (profile base f n) runtime source (sequence_op k) (entry f n k).
  Proof.
    iIntros "!>" (p x w _) "[[-> Hx] ->] [%Hsafe Hw]".
    iPoseProof (ArrayEnd.selected γ η base f n k Source w (routed_source _ _ _ Hsafe)
      with "[Hx] Hw") as "H"; first by iFrame.
    iApply (run_wand (entry f n k) with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hx Hw]".
    have [Hafter _] := contract_safe _ _ _ _ _ _ _ Hsafe Hstep.
    iExists after. iFrame. done.
  Qed.

  Lemma execute f n k w :
    hold Source -∗ runtime w None ==∗ ∃ out after,
      ⌜action f n k Source w out after⌝ ∗ hold Source ∗
      success_refs (λ x, ⌜separate x⌝ ∗ hold x)%I out ∗ runtime after (pending out).
  Proof.
    iIntros "Hx Hw".
    iPoseProof (implementation f n k) as "#Hcall".
    iDestruct "Hw" as "[%Hsafe Hw]".
    iPoseProof ("Hcall" $! Source Source w with "[] [Hx] [Hw]") as "Hrun".
    - iPureIntro. by destruct k.
    - by iFrame.
    - by iFrame.
    - iMod (run_owned _ _ (raw f n k) Source _ (realization γ η f n k) with "Hrun")
        as (out v) "[Href Hpost]".
      iDestruct "Hpost" as (after Hstep) "[[[_ Hx] _] Hw]".
      iModIntro. iExists out,after. iFrame. iSplit; first done.
      have [_ Hresult] := contract_safe _ _ _ _ _ _ _ Hsafe Hstep.
      destruct out as [y|e]; last done. iDestruct "Href" as (p _) "[_ Hy]". by iFrame.
  Qed.

  Lemma exact_call f n k w out after :
    effect_at (collect_iterator (protocol f n) k Source) w out after ->
    hold Source -∗ runtime w None ==∗
      hold Source ∗ success_refs (λ x, ⌜separate x⌝ ∗ hold x)%I out ∗
      runtime after (pending out).
  Proof.
    iIntros (Hrun) "Hx [%Hsafe Hw]".
    iMod (execute f n k w with "Hx [Hw]") as (r last Hstep) "H"; first by iFrame.
    apply (SequenceIterator.selected _ _ _ _ _ _ _ _ (routed_source base k w Hsafe))
      in Hstep as [Hactual _].
    apply Hrun in Hactual as [-> ->]. done.
  Qed.

  Lemma initial xs :
    GraphTransition.state γ pool η (start xs) None -∗ runtime (start xs) None.
  Proof.
    iIntros "Hw". iSplit; first by iPureIntro; apply safe_start.
    iFrame. rewrite /kept /= RootExchange.none. done.
  Qed.
End Binding.
