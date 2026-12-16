From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing KeywordEdit KeywordHeap.
From SnakeEyes.Iris Require Import Ownership Collection Tracing TracingUpdates MethodGraph
  CountedGraph OperatorPhase Contract.

From SnakeEyes.Iris Require Export KeywordGraph.

Section Edit.
  Context `{!objectsG Σ nat}.
  Local Existing Instance objects_mapG.
  Variable γ : object_names.

  (* The old heap has a record for [early]. Updating the dictionary
     replaces only the row edges. No user root is lost in this step. *)
  Lemma replace_rows mode rs :
    tracing_state γ (image mode false) rs ==∗ tracing_state γ (image mode true) rs.
  Proof.
    iIntros "[(%Hclosed & %Hroots & Hmap & Hrs) Hfacts]".
    have Hlookup : records (image mode false) !! dictionary = Some (table mode false).
    { apply lookup_omap_id_Some. apply table_edges. }
    iDestruct (big_sepM_insert_acc _ _ _ _ Hlookup with "Hfacts") as "[Hd Hreplace]".
    iMod (ghost_map_update (Some (table mode true)) with "Hmap Hd") as "[Hmap Hd]".
    have Hreplace : <[dictionary := Some (table mode true)]> (image mode false) = image mode true.
    { by rewrite /image insert_insert. }
    iEval (rewrite Hreplace) in "Hmap".
    iModIntro. iSplitL "Hmap Hrs".
    - rewrite /object_store. iFrame. iPureIntro. split; first apply image_closed.
      intros x Hx. rewrite -Hreplace. by apply live_insert, Hroots.
    - rewrite -Hreplace /group_facts /records omap_insert /=.
      iApply ("Hreplace" with "Hd").
  Qed.

  Definition retired_if_deleted w :=
    if gone (behavior w) (compared w) then retired γ early else emp%I.

  Lemma change_rows w after :
    change w after ->
    tracing_state γ (heap w) reserved -∗ retired_if_deleted w ==∗
    tracing_state γ (heap after) reserved ∗ retired_if_deleted after.
  Proof.
    destruct w as [mode before history], after as [other now log].
    intros [Heq Hchange]. simpl in Heq. subst other.
    destruct before,now; try by iIntros "$ $".
    - exfalso. discriminate (Hchange eq_refl).
    - iIntros "Hs _".
      have Hheap : heap (Scene mode false history) = image mode false by destruct mode.
      iEval (rewrite Hheap) in "Hs". iMod (replace_rows with "Hs") as "Hs".
      have Hclosed := closed (Scene mode true log).
      unfold heap in Hclosed. unfold heap, retired_if_deleted.
      cbn [behavior compared] in Hclosed |- *.
      destruct (gone mode true) eqn:Hg; last by iFrame.
      iApply (traced_retire _ _ _ _ _ (attached mode true) absent_root with "Hs").
      by apply closed_after_retirement.
  Qed.
End Edit.

Section Immediate.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition immediate : policy Σ := Policy heap reserved (retired_if_deleted γ).

  Lemma immediate_valid : valid_policy γ immediate.
  Proof. split; first done. split; [done|exact (change_rows γ)]. Qed.

  Context `{!ghost_varG Σ (scene * phase)}.
  Variable η : gname.
  Definition state := KeywordGraph.state γ η immediate.
  Definition runtime := KeywordGraph.runtime γ η immediate.
  Definition held := KeywordGraph.held γ η immediate.

  Lemma acquire w after kind :
    change w after ->
    (forall x, contents kind = Some x -> live (heap after) x) ->
    runtime w None ==∗ state after kind.
  Proof. apply KeywordGraph.acquire, immediate_valid. Qed.

  Lemma publish w x :
    held w x ==∗ held (note (Store x) w) x.
  Proof. apply KeywordGraph.publish, immediate_valid. Qed.

  Lemma discard w x :
    held w x ==∗ runtime (note (Drop x) w) None.
  Proof. apply KeywordGraph.discard, immediate_valid. Qed.
End Immediate.
