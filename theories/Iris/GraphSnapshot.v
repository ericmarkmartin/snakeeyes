From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed GraphTuple
  SequenceStorage SequenceProducts HintExample ArrayDrainExample ArraySchedule GraphCollection
  GraphCollectionAPI GraphIndex.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage QueueSchedule
  Reference OptionalObject Publication Array ArrayAcquire Loan StorageRead Realization GraphHandles
  GraphIndicator GraphRoots CountedGraph GraphTuple GraphCollection GraphCollectionAPI.

From SnakeEyes.Runtime Require Import Collections Remainder SnapshotIndex SnapshotRetirement.
From SnakeEyes.Iris Require Import Methods ObjectCall Temporary Remainder GraphCollectionDrop
  SnapshotIndex SnapshotRetirement GraphReclaim GraphIndex.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation exc := (index_id reserve).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation same := (@eq (option Id)).
  Local Notation address := (λ _ : state, @id Id).
  Local Notation valid := (λ w : state, live (heap w)).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation active := (runtime cfg γ η δ ζ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation answer xs i := (tuple_answer exc (at_index xs i)).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (i : Z) (xs : list Id).

  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation step := (convert cfg f n ListPayload).
  Local Notation completed := (evaluate cfg reserve f n).
  Local Notation final := (retired_world cfg f n).
  Local Notation invoke := (strong cfg reserve γ η δ ζ ListPayload).

  (* A successful read can add a caller root. A failed read adds
     the indicator root instead. Neither aliases the private list. *)
  Lemma disposable_read w rs i :
    counted w rs None -∗
    ⌜match (step w).1 with
      | Returned x => disposable cfg (step w).2 (acquired rs (answer (waiting w) i))
                        (pending (answer (waiting w) i)) x
      | Raised _ => True
      end⌝.
  Proof.
    iIntros "Hw". iDestruct (valid_count with "Hw") as %(Hsafe & _).
    rewrite /convert. destruct (spare w) as [|x later] eqn:Hspare; first done.
    destruct (forecast _ _ _ _); first done.
    iDestruct (fresh_disposable cfg γ η δ ζ w rs x later ListPayload Hspare
      with "Hw") as %[Hfree Hnot].
    iPureIntro. destruct (at_index (waiting w) i) as [y|] eqn:Hi.
    - apply disposable_extra; first done. intros ->. apply Hnot. by eapply index_member.
    - apply disposable_error; first done. exact (distinct_from_live w x exc
        (GraphCollection.fresh cfg w x later Hsafe Hspare) (index_live reserve w Hsafe)).
  Qed.

  Definition tombstone w :=
    match (step w).1 with Returned x => retired γ x | Raised _ => emp%I end.

  Lemma exact_roots w rs i :
    let out := (completed w i).1 in
    counted w rs None ==∗
    counted (final w) (acquired rs out) (pending out) ∗ success_refs hold out ∗ tombstone w.
  Proof.
    iIntros (out) "Hw". iDestruct (disposable_read w rs i with "Hw") as %Hfree.
    iMod (perform cfg γ η δ ζ rs w f n ListPayload with "Hw") as "(Hw & Htemp & Hshape)".
    rewrite /out /evaluate /retired_world /tombstone.
    destruct (step w) as [[x|e] mid] eqn:Hstep; last by iFrame.
    have Hrow := proj1 (GraphCollection.result cfg w f n ListPayload x mid Hstep).
    iPoseProof (GraphIndex.counted_read cfg reserve γ η δ ζ ListPayload mid
      (rs ⊎ {[+ x +]}) x (waiting w) i Hrow with "Hw") as "H".
    iMod (realize_strong cfg reserve γ η δ ζ ListPayload _ _ with "H")
      as (v) "[Href Hw]".
    iEval (rewrite return_swap) in "Hw".
    iDestruct "Hshape" as "[Hd _]".
    iMod (release_private cfg γ η δ ζ mid _ _ x _ _ _ Hfree with "Hw Htemp Hd")
      as "[$ $]".
    iModIntro. destruct (at_index (waiting w) i) as [y|]; last done.
    by iDestruct "Href" as (h _) "[_ $]".
  Qed.

  Variable base : collection_model state Id Id.
  Local Notation m := (GraphCollectionAPI.model cfg base f n).
  Local Notation src := (source_id cfg).
  Local Notation source := (receiver cfg γ).
  Local Notation make := (raw cfg γ η δ ζ f n ListPayload).
  Local Notation first := (collect_call m SequenceList).
  Local Notation post i := (index_post table active source loan same first
    Remainder.inert src src i).

  Lemma conclude w i v :
    safe cfg w -> post i w v -∗
    hold src ∗ success_refs hold (completed w i).1 ∗
    active (completed w i).2 (pending (completed w i).1).
  Proof.
    iIntros (Hsafe) "[[[_ Hx] _] H]". iDestruct "H" as (out last Hstep) "H".
    apply (proj2 (Runtime.GraphIndex.computed cfg reserve f n base w i Hsafe)) in Hstep as [-> ->].
    iFrame "Hx". destruct (completed w i).1 as [y|e].
    - iDestruct "H" as "[Href $]". by iDestruct "Href" as (h _) "[_ $]".
    - by iDestruct "H" as "[_ $]".
  Qed.

  (* Replay the same call protocol as the verified C body. Reclamation
     is a subsequent service. This public contract hides the shape and
     the exact number of roots, as the three C API contracts do. *)
  Lemma execute w i :
    hold src -∗ active w None ==∗
    hold src ∗ success_refs hold (completed w i).1 ∗
    active (completed w i).2 (pending (completed w i).1).
  Proof.
    iIntros "Hx Hw".
    iAssert ⌜safe cfg w⌝%I as %Hsafe. { iDestruct "Hw" as (rs) "[$ _]". }
    have Hready := proj1 (Runtime.GraphIndex.computed cfg reserve f n base w i Hsafe).
    iPoseProof (run_indexed table active source loan loan (@eq Z) same (λ _, emp%I)
      valid address first Remainder.inert make invoke (graph_drop γ) src src i i w
      eq_refl Hready with "[] [] [] [] [Hx] Hw") as "H".
    - iApply (sequence_unary m active source ListPayload).
      iApply (GraphCollectionAPI.implementation cfg γ η δ ζ f n ListPayload base).
    - iApply strong_contract.
    - iApply GraphCollectionDrop.implementation.
    - iIntros "!>" (p x) "Hx". iFrame. auto.
    - by iFrame.
    - iMod (realize_raw cfg γ η δ ζ f n ListPayload src _ with "H") as (v) "H".
      iDestruct "H" as "[[_ Hnull]|H]".
      + iModIntro. iApply (conclude w i None Hsafe). by iApply "Hnull".
      + iDestruct "H" as (h ->) "[_ H]".
        iMod (realize_strong cfg reserve γ η δ ζ ListPayload _ _ with "H") as (r) "[_ H]".
        iMod (realize_drop γ _ _ with "H") as (_) "H".
        iModIntro. by iApply (conclude w i r Hsafe with "H").
  Qed.
End Graph.
