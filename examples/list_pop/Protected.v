From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSetRelease.
From SnakeEyes.Examples.ListPop Require Import Linked.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.

  (* A separate strong reference outside the modeled heap makes the
     zero-count branch of Py_DECREF unreachable for this identity.
     Other items may still be finalized and re-enter the runtime. *)
  Definition protected_effects : sequence_effects Id loc :=
    {| family_class := family_class effects;
       on_index_error := on_index_error effects;
       on_build_error := on_build_error effects;
       on_item_release := λ y before after, on_item_release effects y before after ∧
         ((0 < outside y)%nat -> after = before);
       tuple_is_shared := tuple_is_shared effects |}.

  Lemma protect_entries xdec :
    list_release_entries token γ η ptr outside resident reserve effects xdec -∗
    list_release_entries token γ η ptr outside resident reserve protected_effects xdec.
  Proof.
    iIntros "Hdrop".
    iDestruct "Hdrop" as (step dealloc check) "(Hxdec & Hdec & Hcheck & #Hfree)".
    iExists step, dealloc, check.
    iFrame "Hxdec Hdec Hcheck".
    iIntros "!>" (x w roots pool err d Hx Hnone Hext Hlive) "Hseq Hothers Hrows Hreserve Hzero".
    iPoseProof ("Hfree" $! x w roots pool err d
      with "[//] [//] [//] [//] Hseq Hothers Hrows Hreserve Hzero") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (after Hrelease) "Hw".
    iExists after. iFrame "Hw". iPureIntro. split; first done.
    rewrite /external_count in Hext. lia.
  Qed.

  Lemma protect_cleanup dec :
    pop_cleanup token γ η ptr outside resident reserve effects dec -∗
    pop_cleanup token γ η ptr outside resident reserve protected_effects dec.
  Proof.
    iIntros "H". iDestruct "H" as (xdec) "[Hapi Hdrop]".
    iExists xdec. iFrame "Hapi". by iApply protect_entries.
  Qed.
End Linked.
