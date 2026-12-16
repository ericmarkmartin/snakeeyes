From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Ownership SequenceStorage Collection.
From SnakeEyes.Palladium Require Import SequenceSweep.

(* A structural borrow holds a fraction of the owner. Reclaiming
   that owner requires ending the borrow first. Sweeping other
   records can leave the borrow in place. *)
Section Borrow.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (rs : gmultiset Id) (x y : Id).

  Lemma borrow_requires_mark γ η w rs x q family n y :
    sequence_store γ η w rs -∗ candidate_permissions γ η w rs -∗
    structural_borrow γ η x q family n y -∗ ⌜x ∈ mark (sequence_heap w) rs⌝.
  Proof.
    iIntros "Hs [_ Hdead] Hborrow".
    destruct (decide (x ∈ mark (sequence_heap w) rs)); first done.
    iDestruct "Hborrow" as (header items) "[Hpub _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    have Hmember : dead_rows w rs !! x = Some (header,Published family items).
    { by apply map_lookup_filter_Some. }
    iDestruct (big_sepM_lookup _ _ _ _ Hmember with "Hdead") as "Hfull".
    iDestruct "Hpub" as "[_ Hpart]".
    iDestruct (ghost_map_elem_ne with "Hfull Hpart") as %Hne. done.
  Qed.

  Context {E : Type} (effects : sequence_effects Id E).

  Theorem sweep_borrow γ η w rs x q family n y :
    sequence_store γ η w rs -∗ candidate_permissions γ η w rs -∗
    structural_borrow γ η x q family n y ==∗
      sequence_store γ η (sweep_sequences w rs) rs ∗
      structural_borrow γ η x q family n y ∗ retired_facts γ (candidates (sequence_heap w) rs) ∗
      ⌜live (sequence_heap (sweep_sequences w rs)) y ∧
        ∃ items, contents (storage_arrays effects) family (sweep_sequences w rs) x = Some items ∧
          at_index items n = Some y⌝.
  Proof.
    iIntros "Hs Hdead Hborrow".
    iMod (collect_sequences with "Hs Hdead") as "[Hs Hretired]".
    iDestruct (borrow_valid effects with "Hs Hborrow")
      as %(Hlive & items & Hcontents & Hindex & _).
    iModIntro. iFrame. iPureIntro. split; first done. by exists items.
  Qed.
End Borrow.
