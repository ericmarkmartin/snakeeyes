From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory LinearSet LinearAdd SetFold TupleSnapshot TupleSet.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphHandles GraphIndicator
  GraphRoots Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import ReleaseAll DictRealization DictionaryState LinearAdd SetRealization.

Section Populate.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Context {limit : Z}.
  Variable common : hash_value limit.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Local Notation good w := (valid common target w target).
  Implicit Types (w : state) (xs : list Id) (key : Id).
  Local Notation put := (insert γ η κ ζ common).
  Local Notation drop := (drop_input γ).

  (* Consume one pin after each insertion. A duplicate follows the
     same path. The linear equality and growth profile never throws. *)
  Definition consume : binding Σ Id unit.
  Proof.
    refine {| run := λ key Φ, run put (target,key) (λ out, match out with
      | Returned _ => run drop key Φ
      | Raised _ => False%I
      end) |}.
    iIntros (key Φ Ψ) "H Hk".
    iApply (run_wand put with "H"). iIntros ([u|e]) "H"; last done.
    by iApply (run_wand drop with "H Hk").
  Defined.

  Definition fill := drain_binding consume.

  Lemma realize_consume : realizable consume.
  Proof.
    iIntros (key Φ) "H".
    iMod (realize_insert γ η κ ζ common (target,key) _ with "H") as ([u|e]) "H"; last done.
    by iApply (realize_drop_input γ key).
  Qed.

  Lemma realize_fill : realizable fill.
  Proof. apply realize_drain, realize_consume. Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable exc : Id.
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).

  Lemma run_consume w key (Φ : unit -> iProp Σ) :
    good w -> hold target -∗ hold key -∗ runtime w None -∗
    (hold target -∗ runtime (inserted common w target key) None -∗ Φ tt) -∗
    run consume key Φ.
  Proof.
    iIntros (Hgood) "Hx Hkey Hw Hk".
    iPoseProof (insert_correct γ η κ ζ δ target exc common exc) as "#Hput".
    iPoseProof ("Hput" $! target key w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand put with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[Hx Hkey] Hw]".
    apply (insert_at common target exc exc _ _ _ Hgood) in Hstep as [-> ->].
    iPoseProof (SetState.deferred_drop γ η κ ζ δ target exc) as "#Hdrop".
    iApply (run_wand drop with "(Hdrop Hkey Hw)"). iIntros ([]) "H".
    iDestruct "H" as (last ->) "Hw". by iApply ("Hk" with "Hx Hw").
  Qed.

  Lemma run_fill w xs (Φ : unit -> iProp Σ) :
    good w -> hold target -∗ list_roots γ xs -∗ runtime w None -∗
    (hold target -∗ runtime (populate common target w xs) None -∗ Φ tt) -∗
    run fill xs Φ.
  Proof.
    induction xs as [|key rest IH] in w |- *; iIntros (Hgood) "Hx Hkeys Hw Hk".
    - by iApply ("Hk" with "Hx Hw").
    - iDestruct "Hkeys" as "[Hkey Hkeys]".
      iApply (run_consume _ key _ Hgood with "Hx Hkey Hw").
      iIntros "Hx Hw".
      iApply (IH _ (proj1 (inserted_members _ _ _ _ key Hgood)) with "Hx Hkeys Hw Hk").
  Qed.
End Populate.
