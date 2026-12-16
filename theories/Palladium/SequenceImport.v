From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Ownership Size SequenceStorage RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import Resources Typing Sequences Length.

(* The graph and the sequence table can contain unrelated objects,
   unfinished builders and tombstones. The snapshot retains all live
   record permissions and all table entries. A reader can take just
   the published fraction it needs and release it after the call. *)
Section Snapshot.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (x : Id) (header : sequence_header Id) (family : array_kind) (items : list Id).

  Definition payload_permissions η w : iProp Σ :=
    ([∗ map] x ↦ entry ∈ payloads w, x ↪[η] entry)%I.

  Definition sequence_snapshot γ η w : iProp Σ :=
    (group_facts γ (records (sequence_heap w)) ∗ payload_permissions η w)%I.

  Lemma snapshot_row γ η w x header family items :
    consistent w ->
    payloads w !! x = Some (header,Published family items) ->
    sequence_snapshot γ η w -∗ published γ η x 1 header family items ∗
      (published γ η x 1 header family items -∗ sequence_snapshot γ η w).
  Proof.
    iIntros (Hvalid Hrow) "[Hfacts Hrows]".
    have Hrecord := Hvalid _ _ _ Hrow.
    have Hlookup : records (sequence_heap w) !! x = Some (sequence_record header (Published family items))
      by rewrite /records lookup_omap Hrecord.
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hlookup with "Hfacts") as "[Hd Hrestore]".
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hrow with "Hrows") as "[He Hclose]".
    iSplitL "Hd He"; first by iFrame.
    iIntros "[Hd He]". iSplitL "Hd Hrestore"; [by iApply "Hrestore"|by iApply "Hclose"].
  Qed.

  (* Exactly the supplied multiset of roots is installed. No live
     object has to be scheduled for collection at initialization. *)
  Lemma import_sequences w (rs : gmultiset Id) :
    heap_closed (sequence_heap w) -> consistent w -> rooted (sequence_heap w) rs ->
    ⊢ |==> ∃ γ η, sequence_store γ η w rs ∗ sequence_snapshot γ η w ∗
      ([∗ mset] x ∈ rs, root γ x) ∗ prior_retirements γ (sequence_heap w).
  Proof.
    iIntros (Hclosed Hvalid Hroots).
    iMod (bootstrap_graph (sequence_heap w) rs Hclosed Hroots)
      as (γ) "([Hs Hfacts] & Hdead & Hroots)".
    iMod (ghost_map_alloc (payloads w)) as (η) "[Ha Hrows]".
    iModIntro. iExists γ, η. rewrite /sequence_store /sequence_snapshot /payload_permissions.
    by iFrame.
  Qed.

  Theorem bootstrap_snapshot w methods xs fault :
    heap_closed (sequence_heap w) -> consistent w ->
    Forall (live (sequence_heap w)) xs -> live (sequence_heap w) fault ->
    ⊢ |==> ∃ γ η,
      list_roots γ xs ∗
      graph_runtime objects γ id (sequence_extra fault γ η) (SequenceState w methods) None ∗
      sequence_snapshot γ η w.
  Proof.
    iIntros (Hclosed Hvalid Hlive Hfault).
    iMod (import_sequences w ∅ Hclosed Hvalid) as (γ η) "(Hseq & Hsnap & _)".
    { intros z Hz. multiset_solver. }
    iDestruct "Hseq" as "(_ & Hs & Ha)".
    iMod (acquire_list_roots _ _ _ _ Hlive with "Hs") as "[Hs Hlocals]".
    iMod (root_acquire _ _ _ _ Hfault with "Hs") as "[Hs Hfault]".
    iModIntro. iExists γ, η. iFrame "Hlocals Hsnap".
    rewrite state_store /sequence_store. iExists _. by iFrame.
  Qed.
End Snapshot.
