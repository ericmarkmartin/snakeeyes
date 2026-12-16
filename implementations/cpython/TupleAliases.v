From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts ReleaseCounts LinkCounts
  ReferenceWrappers ReleaseCode ReservePool ListCounts ListRuntime ListDeleteRelease
  TupleCollectModel TupleCommit.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id}.
  Implicit Types (w : sequence_world Id) (x source : Id).

  Lemma self_list_edges w source h :
    consistent w -> payloads w !! source = Some (h, Published ListPayload [source;source]) ->
    (2 ≤ multiplicity source (graph_incoming (sequence_heap w)))%nat.
  Proof.
    intros Hconsistent Hrow.
    have Hsource : object_at (sequence_heap w) source (list_record h [source;source]) :=
      Hconsistent _ _ _ Hrow.
    rewrite (incoming_existing _ _ _ Hsource) list_record_edges /= !list_to_set_disj_app /=.
    rewrite !multiplicity_disj_union !multiplicity_singleton_eq. lia.
  Qed.

  (* The self-referential source already has two incoming edges.
     The tuple adds another two, even though all four point to it. *)
  Lemma self_pair_edges (effects : sequence_effects Id loc) w source h x :
    consistent w -> payloads w !! source = Some (h, Published ListPayload [source;source]) ->
    new_tuple_at effects w x ->
    (4 ≤ multiplicity source (graph_incoming
      (sequence_heap (copied effects w TuplePayload x [source;source]))))%nat.
  Proof.
    intros Hconsistent Hrow [Hfresh _].
    have Hbefore := self_list_edges _ _ _ Hconsistent Hrow.
    rewrite /copied /put_payload /= incoming_insert // tuple_record /record_edges /=.
    rewrite map_to_list_empty /= !multiplicity_disj_union !multiplicity_singleton_eq. lia.
  Qed.

  Context `{!refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).

  (* A pair of caller roots forces a nonunique count even with no
     outside or graph references. A saturated word need only satisfy
     the immortal lower bound, which is also sufficient for the test. *)
  Lemma two_root_words w err x :
    root γ x -∗ root γ x -∗ runtime w err -∗
    root γ x ∗ root γ x ∗ ∃ n,
      ⌜2 + Z.of_nat (external_count (λ _, outside) (sequence_heap w) x) ≤ n ∨
        immortal_threshold ≤ n⌝ ∗
      low_count (ptr x) n ∗ upper_half (ptr x) ∗
      (low_count (ptr x) n -∗ upper_half (ptr x) -∗ runtime w err).
  Proof.
    iIntros "Hx Hy Hw".
    iDestruct "Hw" as (roots pool Hr)
      "((%Hconsistent & Hstore & Hauth) & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (aliases_count with "Hstore Hx Hy") as %Hroots.
    iDestruct (root_live with "Hstore Hx") as %[entry Hx].
    iEval (rewrite /physical_counts (big_sepM_delete _ _ _ _ Hx)) in "Hcounts".
    iEval (rewrite /upper_words (big_sepM_delete _ _ _ _ Hx)) in "Hupper".
    iDestruct "Hcounts" as "[Hcell Hrest]". iDestruct "Hupper" as "[Hhi Hupper]".
    iDestruct "Hcell" as (n Hcount) "Hword".
    iFrame "Hx Hy". iExists n. iSplit.
    { iPureIntro. rewrite /count_matches in Hcount. lia. }
    iFrame "Hword Hhi". iIntros "Hword Hhi".
    iExists roots, pool. iFrame "Hrows Hreserve". iSplit; first done.
    iSplitL "Hstore Hauth"; first by iFrame.
    iSplitR "Hhi Hupper".
    - rewrite /physical_counts (big_sepM_delete _ _ _ _ Hx). iFrame "Hrest". iExists n. by iFrame.
    - rewrite /upper_words (big_sepM_delete _ _ _ _ Hx). by iFrame.
  Qed.

  (* Expose the real low word while preserving enough state to close
     the runtime. Saturated and immortal counts also satisfy the bound. *)
  Lemma two_roots_four_edges w err x :
    (4 ≤ multiplicity x (graph_incoming (sequence_heap w)))%nat ->
    root γ x -∗ root γ x -∗ runtime w err -∗
    root γ x ∗ root γ x ∗ ∃ n, ⌜6 ≤ n⌝ ∗ low_count (ptr x) n ∗
      (low_count (ptr x) n -∗ runtime w err).
  Proof.
    iIntros (Hedges) "Hx Hy Hw".
    iDestruct (two_root_words with "Hx Hy Hw") as "($ & $ & %n & %Hn & Hlo & Hhi & Hback)".
    iExists n. iFrame "Hlo". iSplit.
    { iPureIntro. rewrite /external_count /immortal_threshold in Hn. lia. }
    iIntros "Hlo". by iApply ("Hback" with "Hlo Hhi").
  Qed.

  Definition tuple_drop api :=
    (∃ xdec, fntbl_entry api (impl_Py_DecRef xdec) ∗ guarded_drop xdec)%I.

  Lemma wp_tuple_alias_drop api x w err :
    (0 < multiplicity x (graph_incoming (sequence_heap w)))%nat ->
    tuple_drop api -∗ root γ x -∗ runtime w err -∗
    WP call_ptr api (ptr x) {{ _, runtime w err }}.
  Proof.
    iIntros (Hedge) "(%xdec & Hapi & Hcode) Hx Hw".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hapi").
    iApply (wp_guarded_drop with "Hcode Hx Hw"). rewrite /external_count. lia.
  Qed.
End Counts.
