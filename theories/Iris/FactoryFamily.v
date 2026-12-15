From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Mutation SequenceStorage
  DictStorage SetStorage LinearSet SetFactory SetFamily.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles ObjectCall Keyed Mutation
  SetStorage SetState SetFactory FactoryMeasure SetFamily SetQuery LinearAdd LinearRemoval.

(* Lift the public table interface to the constructor's runtime.
   The class and table preconditions themselves ensure that the
   destination is installed, even when reached through an alias. *)
Section Factory.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Context {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variables target exc negative : Id.
  Local Notation state := (set_world Id).
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ exc).
  Local Notation installed := (set_runtime γ η κ ζ δ target exc).
  Local Notation own := (graph_handle γ).
  Local Notation m := (family classes common target negative exc).
  Implicit Types (w : state) (err : option Id).

  Lemma present_target w err :
    registered w target -> runtime w err -∗ installed w err.
  Proof.
    iIntros ([[header p] Hrow]) "[Hv|$]".
    iDestruct "Hv" as "[[%Hfree _] H]". iDestruct "H" as (rs) "[[_ [_ %Hconsistent]] _]".
    have Hobj := proj2 (proj2 (Hconsistent _ _ _ Hrow)).
    rewrite /object_at in Hobj. rewrite /SetFactory.fresh /SetFactory.heap Hobj in Hfree.
    discriminate.
  Qed.

  Lemma lift_pair {A} (allowed : state -> Id -> Id -> Prop)
      (action : Id -> Id -> effect state A Id) entry :
    (forall w x key, allowed w x key -> registered w target) ->
    keyed_spec installed own own allowed action entry -∗
    keyed_spec runtime own own allowed action entry.
  Proof.
    intros Hreg. iIntros "#H !>" (p q x key w Hallowed) "Hp Hq Hw".
    iDestruct (present_target w None (Hreg _ _ _ Hallowed) with "Hw") as "Hw".
    iPoseProof ("H" $! p q x key w with "[//] Hp Hq Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame "Hrefs".
    iSplit; first done. by iRight.
  Qed.

  Lemma mutable_registered w x :
    mutable_set m w x -> registered w target.
  Proof. by intros [[-> [Hreg _]] _]. Qed.

  Lemma factory_contains :
    ⊢ key_spec runtime own m (ContainsKey SetTable) (contains γ η κ ζ common).
  Proof.
    iApply (lift_pair with "[]").
    - by intros w x key [_ [frozen [[-> [Hreg _]] _]]].
    - iApply family_contains.
  Qed.

  Lemma factory_add :
    ⊢ set_add_spec runtime own m (add γ η κ ζ common).
  Proof.
    iApply (lift_pair with "[]").
    - intros w x key. apply mutable_registered.
    - iApply family_add.
  Qed.

  Lemma factory_discard :
    ⊢ key_spec runtime own m DiscardKey (discard γ η κ ζ common).
  Proof.
    iApply (lift_pair with "[]").
    - intros w x key. apply mutable_registered.
    - iApply family_discard.
  Qed.

  Lemma factory_clear :
    ⊢ set_clear_spec runtime own m (clear γ η κ ζ).
  Proof.
    iIntros "!>" (p x w Hmut) "Hp Hw".
    iDestruct (present_target w None (mutable_registered _ _ Hmut) with "Hw") as "Hw".
    iPoseProof (family_clear γ η κ ζ classes target δ exc common negative) as "#H".
    iPoseProof ("H" $! p x w with "[//] Hp Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (u) "[$ Hpost]".
    iDestruct "Hpost" as (after Hstep) "Hw". iExists after. iSplit; first done. by iRight.
  Qed.

  Lemma factory_pop :
    ⊢ set_pop_spec runtime own m
      (owned_binding (@eq (option Id)) own (pop γ η κ ζ δ exc)).
  Proof.
    iIntros "!>" (p x w Hmut) "Hp Hw".
    iDestruct (present_target w None (mutable_registered _ _ Hmut) with "Hw") as "Hw".
    iPoseProof (family_pop γ η κ ζ classes target δ exc common negative) as "#H".
    iPoseProof ("H" $! p x w with "[//] Hp Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (after Hstep) "[Hp Hw]". iExists after. iFrame "Hp".
    iSplit; first done. by iRight.
  Qed.
End Factory.
