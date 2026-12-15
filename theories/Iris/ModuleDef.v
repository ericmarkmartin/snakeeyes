From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ModuleDef.
From SnakeEyes.Iris Require Import Contract.

Local Open Scope Z_scope.

Section Registration.
  Context {Σ : gFunctors} {W D E V : Type}.
  Variable m : numbering W D.
  Variable limit : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable header : W -> D -> iProp Σ.
  Variable denotes : V -> D -> Prop.

  (* The definition itself supplies the result. This contract accounts
     for the static header without minting a new strong reference. *)
  Definition post d w saved v : iProp Σ :=
    (⌜denotes v d⌝ ∗ ∃ after, ⌜initialize m limit d w after⌝ ∗
       header after d ∗ runtime after saved)%I.

  Definition init_spec (entry : binding Σ D V) : iProp Σ :=
    (□ ∀ d w saved, ⌜can_init m limit d w⌝ -∗ header w d -∗ runtime w saved -∗
      run entry d (post d w saved))%I.

  Lemma run_repeat entry d w saved :
    can_init m limit d w ->
    init_spec entry -∗ header w d -∗ runtime w saved -∗
    run entry d (λ _, run entry d (post d w saved)).
  Proof.
    iIntros (Hready) "#Hapi Hd Hw".
    iApply (run_wand with "(Hapi [//] Hd Hw)"). iIntros (v) "[_ H]".
    iDestruct "H" as (mid Hfirst) "[Hd Hw]".
    iPoseProof ("Hapi" $! d mid saved with "[] Hd Hw") as "H".
    { iPureIntro. exact (reusable _ _ _ _ _ Hfirst). }
    iApply (run_wand with "H"). iIntros (z) "[$ H]".
    iDestruct "H" as (after Hlast) "[Hd Hw]".
    apply (idempotent _ _ _ _ _ _ Hfirst) in Hlast. subst after.
    iExists mid. by iFrame.
  Qed.

  Lemma run_index entry d w saved :
    can_init m limit d w ->
    init_spec entry -∗ header w d -∗ runtime w saved -∗
    run entry d (λ _, ∃ after,
      ⌜initialize m limit d w after ∧
        0 < index m after d ∧ index m after d = assigned m d w⌝ ∗
      header after d ∗ runtime after saved)%I.
  Proof.
    iIntros (Hready) "#Hapi Hd Hw".
    iApply (run_wand with "(Hapi [//] Hd Hw)"). iIntros (v) "[_ H]".
    iDestruct "H" as (after Hstep) "[Hd Hw]". iExists after. iFrame.
    iPureIntro. split; [done|exact (proj2 (initialized _ _ _ _ _ Hstep))].
  Qed.
End Registration.
