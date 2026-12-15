From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed
  SequenceStorage SequenceProducts ArrayTransfer HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection.
From SnakeEyes.Iris Require Import Contract Ownership RootList SequenceStorage
  ArrayTransfer QueueSchedule Methods Realization GraphIndicator GraphRoots CountedGraph.

From SnakeEyes.Runtime Require Import Collections SequenceIterator GraphCollectionAPI.
From SnakeEyes.Iris Require Import Effects CollectionCall Collections ObjectCall Publication
  RealizeEffects RealizePublication RealizeOwned GraphHandles GraphCollection.

Section API.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation ops := (operations cfg).
  Local Notation hold := (root γ).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation src := (source_id cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation result := (api_result Id Id).

  Definition runtime w err := (∃ rs, counted w rs err)%I.
  Definition receiver p x := (loan p x ∗ ⌜x = src⌝)%I.

  Variable f : failure.
  Variable n : Length.length_value maximum.
  Variable k : array_kind.
  Local Notation compute := (convert cfg f n k).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation shape w := (receipt cfg γ η w k).

  (* The stronger operation returns the full shape permission and the
     actual sequence of writes. The public contract hides that receipt. *)
  Definition worker : binding Σ Id result.
  Proof.
    refine {| run := λ p Φ, (∃ w rs, let answer := compute w in
      ⌜p = src⌝ ∗ hold src ∗ counted w rs None ∗
      (hold src -∗ counted answer.2 (acquired rs answer.1) (pending answer.1) -∗
         success_refs hold answer.1 -∗ shape w answer.1 -∗ Φ answer.1))%I |}.
    iIntros (p Φ Ψ) "H Hk". iDestruct "H" as (w rs) "(-> & Hx & Hw & H)".
    iExists w,rs. iFrame. iSplit; first done.
    iIntros "Hx Hw Hr Hshape". iApply "Hk". by iApply ("H" with "Hx Hw Hr Hshape").
  Defined.

  Definition raw := publish_binding worker publish_logical.
  Definition entry := owned_binding (E:=Id) (@eq (option Id)) loan raw.

  Lemma realize_worker : realizable worker.
  Proof.
    iIntros (p Φ) "H". iDestruct "H" as (w rs) "(-> & Hx & Hw & Hk)".
    iMod (perform cfg γ η δ ζ rs w f n k with "Hw") as "(Hw & Hr & Hshape)".
    iModIntro. iExists (compute w).1. by iApply ("Hk" with "Hx Hw Hr Hshape").
  Qed.

  Lemma realize_raw : realizable raw.
  Proof. apply realize_publication; [apply realize_worker|apply realize_logical]. Qed.

  Lemma realize_entry : realizable entry.
  Proof. apply realize_owned, realize_raw. Qed.

  Variable base : collection_model state Id Id.
  Local Notation m := (GraphCollectionAPI.model cfg base f n).
  Local Notation call := (collect_call m (sequence_op k) src).

  Lemma implementation :
    ⊢ collect_spec m runtime receiver (sequence_op k) entry.
  Proof.
    iIntros "!>" (p x w _) "[[-> Hx] ->] Hw".
    iDestruct "Hw" as (rs) "Hw".
    iAssert ⌜safe cfg w⌝%I as %Hsafe. { iDestruct "Hw" as "[$ _]". }
    iApply (publish_run runtime hold (@eq (option Id)) loan worker publish_logical
      src call w (λ _ _, receiver src src) with "[]"); first iApply logical_publication.
    iExists w,rs. iFrame. iSplit; first done.
    iIntros "Hx Hw Hr _". iExists (compute w).2.
    iSplit; first by iPureIntro; apply (conversion cfg base f n k w Hsafe).
    iFrame "Hr". iSplitL "Hx"; first by iFrame.
    by iExists _.
  Qed.

  Lemma execute w :
    hold src -∗ runtime w None ==∗
    hold src ∗ success_refs hold (compute w).1 ∗ runtime (compute w).2 (pending (compute w).1).
  Proof.
    iIntros "Hx Hw".
    iAssert ⌜safe cfg w⌝%I as %Hsafe.
    { iDestruct "Hw" as (rs) "[$ _]". }
    iPoseProof implementation as "#Hcall".
    iPoseProof ("Hcall" $! src src w with "[] [Hx] Hw") as "H";
      [iPureIntro; by destruct k|by iFrame|].
    iMod (run_owned _ _ raw src _ realize_raw with "H") as (r v) "[Href Hpost]".
    iDestruct "Hpost" as (after Hstep) "[[[_ Hx] _] Hw]".
    apply (conversion cfg base f n k w Hsafe) in Hstep as [-> ->].
    iModIntro. iFrame "Hx Hw". destruct (compute w).1 as [y|e]; last done.
    by iDestruct "Href" as (h _) "[_ $]".
  Qed.
End API.
