From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop DictTransfer.
From SnakeEyes.Iris Require Import Contract Effects Keyed Publication Loop EffectLoop
  BoundedLoop Realization BoundedEffect.
From SnakeEyes.Runtime Require Import Collections DictInsertion PopulateSet.
From SnakeEyes.Iris Require Import DictTransfer KeyedThen ObjectCall LengthConversion
  Collections PopulateSet.

Section Fill.
  Context `{Σ : gFunctors} {W O H E : Type}.
  Variable m : insertion_model W O H E.
  Variable base : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold witness : O -> iProp Σ.
  Local Notation pair := (O * O)%type.
  Local Notation status := (api_result unit E).
  Local Notation plan := (population m).
  Local Notation loan := (logical_handle hold).
  Local Notation allowed := (admitted plan base).
  Local Notation ready := (prepared m base).
  Local Notation copy := (transfer (DictInsertion.dictionary m) (put_key m)).
  Local Notation reserve := (ensure m).
  Variables (preflight walk : binding Σ pair status).

  Definition fill_keys : binding Σ pair status.
  Proof.
    refine {| run := λ a Φ, run preflight a (λ out, match out with
    | Returned _ => run walk a Φ
    | Raised e => Φ (Raised e)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand preflight with "H").
    iIntros ([[]|e]) "H".
    - by iApply (run_wand walk with "H Hk").
    - by iApply "Hk".
  Defined.

  Local Notation reserve_contract := (keyed_spec runtime loan loan allowed reserve preflight).
  Local Notation walk_contract :=
    (transfer_spec (DictInsertion.dictionary m) (put_key m) runtime hold ready walk).

  Lemma fill_correct :
    reserve_contract -∗ walk_contract -∗
    keyed_spec runtime loan loan allowed (fill m) fill_keys.
  Proof.
    iIntros "#Hpre #Hwalk !>" (p q x src w Hadmit) "Hp Hq Hw".
    have Hready : forall u mid, reserve x src w (Returned u) mid -> ready mid x src.
    { intros [] mid Hreserve. by exists w. }
    iPoseProof (run_keyed_then runtime loan loan allowed ready reserve copy preflight walk
      p q x src w Hadmit Hready with "Hpre Hwalk Hp Hq Hw") as "H".
    iApply (run_wand fill_keys with "H").
    iIntros (out) "(Hp & Hq & H)". iDestruct "H" as (after Hstep) "Hw".
    iExists after. by iFrame.
  Qed.

  Variables (alloc : binding Σ bool (api_result O E)) (seal : binding Σ (bool * O) unit)
    (drop : binding Σ O unit).

  Lemma implement_dictionary {V} (denotes : V -> option O -> Prop)
      (owns : O -> O -> iProp Σ) publish frozen :
    eligible_spec plan base runtime witness frozen -∗ allocation_spec plan runtime hold alloc -∗
    reserve_contract -∗ walk_contract -∗ tracking_spec plan base runtime hold seal -∗
    drop_value_spec runtime hold (DictInsertion.release m) drop -∗
    publication_spec runtime hold denotes owns publish -∗
    set_new_spec (dictionary_factory m base) runtime (argument hold witness) frozen
      (owned_binding denotes owns (publish_binding (construct alloc fill_keys seal drop frozen) publish)).
  Proof.
    iIntros "#Hbranch #Halloc #Hpre #Hwalk #Hseal #Hdrop #Hpub".
    iPoseProof (fill_correct with "Hpre Hwalk") as "#Hfill".
    by iApply (implement_constructor plan base runtime hold witness alloc fill_keys seal drop
      denotes owns publish frozen with "Hbranch Halloc Hfill Hseal Hdrop Hpub").
  Qed.

  Lemma realize_fill :
    realizable preflight -> realizable walk -> realizable fill_keys.
  Proof.
    iIntros (Hpre Hwalk a Φ) "H". iMod (Hpre a _ with "H") as ([[]|e]) "H".
    - by iApply (Hwalk a).
    - by iExists (Raised e).
  Qed.
End Fill.
