From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage LinearSet SetFactory SetFamily.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeOwned ObjectCall SetStorage SetState Collections.
From SnakeEyes.Runtime Require Import Mutation.
From SnakeEyes.Iris Require Import Mutation SetQuery LinearAdd LinearRemoval.

(* Applying the class guard leaves the underlying bindings unchanged.
   Mutation requires the mutable class. Both classes admit reads. *)
Section Family.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Variable classes : set_classes Id.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation fact := (set_fact γ ζ target 1).
  Local Notation hold := (root γ).
  Local Notation own := (graph_handle γ).
  Local Notation free w := (SetFactory.fresh target w).
  Local Notation given w := (prepared classes target w).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (frozen : bool) (err : option Id).

  Context `{!ghost_varG Σ (option Id)} {maximum : Z}.
  Variable δ : gname.
  Variable exc : Id.
  Variable common : hash_value maximum.
  Variable negative : Id.
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation m := (family classes common target negative exc).
  Local Notation denotes := (@eq (option Id)).

  Lemma family_contains :
    ⊢ key_spec runtime own m (ContainsKey SetTable) (contains γ η κ ζ common).
  Proof.
    iIntros "!>" (p q x key w [_ [frozen [Hvalid _]]]) "Hp Hq Hw".
    iPoseProof (contains_correct γ η κ ζ δ target exc common negative) as "#H".
    iPoseProof ("H" $! p q x key w with "[] Hp Hq Hw") as "Hrun"; first by iPureIntro; split.
    iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply key_preserved.
  Qed.

  Lemma family_add :
    ⊢ set_add_spec runtime own m (add γ η κ ζ common).
  Proof.
    iIntros "!>" (p q x key w [Hvalid _]) "Hp Hq Hw".
    iPoseProof (add_correct γ η κ ζ δ target exc common negative) as "#H".
    by iApply ("H" $! p q x key w with "[//] Hp Hq Hw").
  Qed.

  Lemma family_discard :
    ⊢ key_spec runtime own m DiscardKey (discard γ η κ ζ common).
  Proof.
    iIntros "!>" (p q x key w [Hvalid _]) "Hp Hq Hw".
    iPoseProof (discard_correct γ η κ ζ δ target exc common negative) as "#H".
    iPoseProof ("H" $! p q x key w with "[//] Hp Hq Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply key_preserved.
  Qed.

  Lemma family_clear :
    ⊢ set_clear_spec runtime own m (clear γ η κ ζ).
  Proof.
    iIntros "!>" (p x w [Hvalid _]) "Hp Hw".
    iPoseProof (clear_correct γ η κ ζ δ target exc common negative) as "#H".
    by iApply ("H" $! p x w with "[//] Hp Hw").
  Qed.

  Lemma family_pop :
    ⊢ set_pop_spec runtime own m (owned_binding denotes own (pop γ η κ ζ δ exc)).
  Proof.
    iIntros "!>" (p x w [Hvalid _]) "Hp Hw".
    iPoseProof (pop_correct γ η κ ζ δ target exc common negative) as "#H".
    by iApply ("H" $! p x w with "[//] Hp Hw").
  Qed.
End Family.
