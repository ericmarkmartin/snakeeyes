From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage.
From SnakeEyes.Iris Require Import Contract Ownership Realization DictionaryState DictionaryCount.

(* Inspect the authoritative world once, then lend the entire runtime
   to the selected implementation. Branches can make further calls. *)
Section Dispatch.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Local Notation state := (dictionary_world Id).
  Context {A B R : Type}.
  Variable project : state -> A -> B.
  Variable branch : B -> binding Σ A R.
  Local Notation choose := (read_dictionary γ η κ project).

  Definition dispatch : binding Σ A R.
  Proof.
    refine {| run := λ a Φ, run choose a (λ b, run (branch b) a Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand choose with "H").
    iIntros (b) "H". by iApply (run_wand (branch b) with "H Hk").
  Defined.

  Lemma realize_dispatch : (∀ b, realizable (branch b)) -> realizable dispatch.
  Proof.
    iIntros (Hbranch a Φ) "H".
    iMod (realize_read_dictionary γ η κ project a _ with "H") as (b) "H".
    by iApply (Hbranch b).
  Qed.

  Variable extra : state -> iProp Σ.
  Local Notation exact := (counted γ η κ δ extra).
  Definition state_token w err := (∃ rs, exact w rs err)%I.

  Lemma run_dispatch a w err Φ :
    state_token w err -∗ (state_token w err -∗ run (branch (project w a)) a Φ) -∗
    run dispatch a Φ.
  Proof.
    iIntros "Hw Hk". iDestruct "Hw" as (rs) "Hw".
    iApply (inspect γ η κ δ extra project a w rs err _ with "Hw").
    iIntros "Hw". iApply "Hk". by iExists rs.
  Qed.
End Dispatch.
