From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing SequenceStorage GraphCollection GraphList.
From SnakeEyes.Iris Require Import Ownership Collection GraphBootstrap RootList SequenceStorage
  QueueSchedule GraphCollection GraphList.

Section Rows.
  Context `{Countable Id}.
  Implicit Types (g : sequence_world Id).

  Definition represented g : gmap Id (object_record Id) :=
    (λ entry, sequence_record entry.1 entry.2) <$> payloads g.

  Definition remaining g := records (sequence_heap g) ∖ represented g.

  Lemma included g :
    consistent g -> represented g ⊆ records (sequence_heap g).
  Proof.
    intros Hok. apply map_subseteq_spec. intros x d.
    rewrite /represented lookup_fmap_Some /records lookup_omap.
    intros ([h phase] & <- & Hrow). by rewrite (Hok _ _ _ Hrow).
  Qed.

  Lemma partition g :
    consistent g ->
    represented g ##ₘ remaining g /\ records (sequence_heap g) = represented g ∪ remaining g.
  Proof.
    intros Hok. split; first by apply map_disjoint_difference_r1.
    symmetry. by apply map_difference_union, included.
  Qed.
End Rows.

Section Bootstrap.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Implicit Types (γ : object_names) (g : sequence_world Id) (rs : gmultiset Id).

  (* Every published row claims the full object record and a matching
     payload share. The remaining records stay available for unrelated
     operations, including finalizers. *)
  Lemma attach γ g rs :
    consistent g -> public g ->
    object_store γ (sequence_heap g) rs -∗
    group_facts γ (records (sequence_heap g)) ==∗ ∃ η,
      sequence_store γ η g rs ∗ rows γ η g ∗ group_facts γ (remaining g).
  Proof.
    iIntros (Hok Hpublic) "Hstore Hfacts".
    destruct (partition g Hok) as [Hd Heq].
    iEval (rewrite /group_facts Heq big_sepM_union //) in "Hfacts".
    iDestruct "Hfacts" as "[Hfacts Hrest]".
    iEval (rewrite /represented big_sepM_fmap) in "Hfacts".
    iMod (ghost_map_alloc (payloads g)) as (η) "[Hauth Hrows]".
    iModIntro. iExists η. iFrame "Hrest".
    iSplitL "Hstore Hauth"; first by rewrite /sequence_store; iFrame.
    rewrite /rows. iSplit; first done. rewrite /payload_fact big_sepM_sep.
    iSplitL "Hfacts"; first done. iApply (big_sepM_impl with "Hrows").
    by iIntros "!#" (x [h phase] _) "H".
  Qed.

  Context `{!ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.

  (* Import an arbitrary closed graph, including subclass headers,
     cyclic lists, unpublished roots and a supply of fresh identities.
     Duplicated item identities keep their full multiplicities. *)
  Lemma start (cfg : collection_config Id) w rs :
    safe cfg w -> consistent (graph w) -> public (graph w) ->
    heap_closed (heap w) -> rooted (heap w) rs ->
    items_live (graph w) (retained w) -> items_live (graph w) (waiting w) ->
    ⊢ |==> ∃ γ η δ ζ, managed cfg γ η δ ζ w rs None ∗
      group_facts γ (remaining (graph w)) ∗ prior_retirements γ (heap w) ∗
      [∗ mset] x ∈ rs, root γ x.
  Proof.
    iIntros (Hsafe Hok Hpublic Hclosed Hroots Hsaved Hnext).
    iMod (bootstrap_graph (heap w) rs Hclosed Hroots) as (γ) "([Hs Hfacts] & Hd & Hr)".
    iMod (acquire_list_roots γ _ rs (retained w) with "Hs") as "[Hs Hsaved]".
    { by apply Forall_forall. }
    iMod (acquire_list_roots γ _ _ (waiting w) with "Hs") as "[Hs Hnext]".
    { by apply Forall_forall. }
    iMod (attach γ (graph w) _ Hok Hpublic with "Hs Hfacts") as (η) "(Hs & Hrows & Hrest)".
    iMod (ghost_var_alloc (None : option Id)) as (δ) "Herror".
    iMod (ghost_var_alloc w) as (ζ) "Hw".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hr Hd Hrest".
    rewrite /managed /count /queue /total. by iFrame.
  Qed.
End Bootstrap.
