From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceClear.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts.

Section Counts.
  Context `{Countable Id}.
  Implicit Types (roots : gmultiset Id) (h : object_heap Id) (x y : Id)
    (header : sequence_header Id) (items : list Id).

  Lemma detached_append roots items y :
    detached_roots roots (items ++ [y]) = detached_roots (roots ⊎ {[+ y +]}) items.
  Proof. induction items as [|x xs IH]; first done. cbn [detached_roots app]. by rewrite IH. Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* Reclassify each edge as a temporary root while preserving the
     actual count cells, including duplicates and self references. *)
  Lemma transfer_clear h roots x header items :
    object_at h x (list_record header items) ->
    let after := <[x := Some (list_record header [])]> h in
    counts h roots -∗ upper_words ptr h -∗
    counts after (detached_roots roots (rev items)) ∗ upper_words ptr after.
  Proof.
    revert h roots. induction items as [|y rest IH]; intros h roots Hx; cbn zeta.
    - rewrite insert_id; last exact Hx. by iIntros "$ $".
    - iIntros "Hcounts Hupper".
      iDestruct (transfer_remove ptr outside h roots x y header [] rest Hx
        with "Hcounts Hupper") as "[Hcounts Hupper]".
      set mid := <[x := Some (list_record header rest)]> h.
      have Hmid : object_at mid x (list_record header rest)
        by rewrite /object_at /mid lookup_insert_eq.
      iDestruct (IH mid _ Hmid with "Hcounts Hupper") as "[Hcounts Hupper]".
      cbn [rev]. rewrite detached_append.
      iEval (rewrite /mid insert_insert_eq) in "Hcounts Hupper". by iFrame.
  Qed.
End Counts.

Section Detach.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).

  Lemma commit_clear w x header items pool err :
    let mid := put_payload w x header (Published ListPayload []) in
    deletion_state token γ η ptr outside resident w x header items -∗
    stored_list token ptr x header [] -∗ reserve pool err ==∗
    runtime mid err ∗ detached_refs γ (rev items).
  Proof.
    iIntros (mid) "Hstate Hentry Hpool".
    iDestruct "Hstate" as (roots Hlive) "(Hseq & Hcounts & Hupper & Hpub & Hrest)".
    iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
    { iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
      iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct (transfer_clear ptr outside _ _ _ _ _ Hx with "Hcounts Hupper")
      as "[Hcounts Hupper]".
    iMod (detach_list with "Hseq Hpub") as "(Hseq & Hpub & $ & _)".
    iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
    iModIntro. iExists (detached_roots roots (rev items)), pool.
    iSplit; first by iPureIntro; apply residents_put. by iFrame.
  Qed.
End Detach.
