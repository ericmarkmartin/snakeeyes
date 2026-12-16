From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ListRuntime TupleCollectModel TupleCommit TuplePrivate.

Local Open Scope Z_scope.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.

  (* Account for every occurrence, even if all slots alias one object.
     This update changes the root authority, leaving the physical counts
     untouched until the new tuple takes over the edges. *)
  Lemma transfer_tuple_roots w roots (ys : list Id) :
    sequence_store γ η w roots -∗
    ([∗ list] s ∈ Some <$> ys, previous_root γ s) ==∗
    ∃ rest, ⌜roots = rest ⊎ list_to_set_disj ys ∧ items_live w ys⌝ ∗
      sequence_store γ η w rest.
  Proof.
    revert roots. induction ys as [|y ys IH]; iIntros (roots) "Hseq Hitems".
    - iModIntro. iExists roots. iFrame. iPureIntro. split.
      + by rewrite list_to_set_disj_nil right_id.
      + intros z. by rewrite elem_of_nil.
    - iDestruct "Hitems" as "[Hy Hitems]".
      iDestruct (sequence_root_live with "Hseq Hy") as %Hy.
      iAssert (⌜y ∈ roots⌝)%I as %Hin.
      { iDestruct "Hseq" as "(_ & Hstore & _)". by iApply (root_present with "Hstore Hy"). }
      iMod (release_sequence_root with "Hseq Hy") as "Hseq".
      iMod (IH with "Hseq Hitems") as (rest [Hrest Hlive]) "Hseq".
      iModIntro. iExists rest. iFrame. iPureIntro. split.
      + rewrite list_to_set_disj_cons. multiset_solver.
      + intros z Hz. rewrite elem_of_cons in Hz. destruct Hz as [->|Hz]; auto.
  Qed.
End Transfer.

Section Publish.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation building := (private_tuple γ ptr outside effects).

  Theorem prepare_private_tuple w x ys :
    new_tuple_at effects w x -> building x (Some <$> ys) -∗ runtime w None ==∗
    ⌜complete_build (storage_construction effects) TuplePayload ys w (Returned x)
      (tuple_ready_world effects w x ys)⌝ ∗
    tuple_ready_row γ η ptr effects x ys ∗ root γ x ∗ runtime (tuple_ready_world effects w x ys) None.
  Proof.
    iIntros (Hfresh) "Hb Hw".
    iDestruct "Hb" as "(%Hout & Hb & Hlo & Hhi & Htype & Hsize & Hsat & Harray & Hitems)".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iMod (transfer_tuple_roots with "Hseq Hitems") as (rest [-> Hlive]) "Hseq".
    iApply (tuple_prepare token γ η ptr outside resident reserve effects w rest pool x ys
      Hr Hfresh Hout Hlive with "Hseq Hcounts Hupper Hrows Hreserve Hlo Hhi Hsat [Hb Htype Hsize Harray]").
    iEval (rewrite length_fmap) in "Hsize". iEval (rewrite tuple_slots_full) in "Harray".
    by iFrame.
  Qed.

  Theorem publish_private_tuple w x ys :
    new_tuple_at effects w x -> building x (Some <$> ys) -∗ runtime w None ==∗
    tuple_row γ η ptr effects x ys ∗ root γ x ∗ runtime (copied effects w TuplePayload x ys) None.
  Proof.
    iIntros (Hfresh) "Hb Hw".
    iMod (prepare_private_tuple _ _ ys Hfresh with "Hb Hw")
      as "(_ & Hready & Hroot & Hw)".
    iMod (publish_ready_tuple token γ η ptr outside resident reserve effects with "Hready Hroot Hw")
      as "(Hrow & Hroot & Hw)".
    iEval (rewrite /copied /tuple_ready_world put_again) in "Hw". iModIntro. by iFrame.
  Qed.
End Publish.
