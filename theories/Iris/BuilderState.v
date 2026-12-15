From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed Construction SequenceStorage BuilderProfile.
From SnakeEyes.Iris Require Import Contract Ownership Reference Construction SequenceStorage
  ConstructionStorage GraphHandles GraphIndicator GraphRoots.

Section Builders.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation class := (payload_class policy).

  (* Both classes and all reserved exceptions have independent roots.
     Equal identities are allowed and still require separate tokens. *)
  Definition class_ticket x : iProp Σ :=
    (root γ x ∗ ∃ q d bases, object_fact γ x q d ∗ ⌜kind d = ClassBases bases⌝)%I.

  Definition reserve_ids :=
    (build_fault policy <$> [NegativeSize; AllocationFailed; InvalidSlot; SharedTuple]) ++
    (array_fault policy <$> [OutOfBounds; ResizeFailed]).

  Definition builder_cache :=
    (class_ticket (class ListPayload) ∗ class_ticket (class TuplePayload) ∗
     [∗ list] e ∈ reserve_ids, root γ e)%I.

  Definition builder_rest (_ : sequence_world Id) (_ : gmultiset Id) err :=
    (error_slot γ ρ err ∗ builder_cache)%I.

  Definition builder_runtime := ConstructionStorage.runtime γ η builder_rest.
  Definition private_payload :=
    ConstructionStorage.building γ η (λ p x : Id, ⌜p = x⌝)%I.

  (* A generic indicator operation can work directly with the graph
     while framing the sequence table and the reserve. *)
  Definition sequence_extra w :=
    (⌜consistent w⌝ ∗ ghost_map_auth η 1 (payloads w) ∗ builder_cache)%I.

  Lemma builder_graph w err :
    builder_runtime w err ⊣⊢ indicator_runtime γ ρ sequence_heap sequence_extra w err.
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (rs) "((%Hc & Hs & Hm) & [Hv He] & Hr)".
      iSplitL "Hs He"; first by iExists rs; iFrame. by iFrame.
    - iIntros "(Hg & Hv & %Hc & Hm & Hr)". iDestruct "Hg" as (rs) "[Hs He]".
      iExists rs. by iFrame.
  Qed.

  Lemma class_ticket_valid w rs x :
    sequence_store γ η w rs -∗ class_ticket x -∗ ⌜is_class (sequence_heap w) x⌝.
  Proof.
    iIntros "(_ & Hs & _) [_ H]". iDestruct "H" as (q d bases) "[Hd %Hkind]".
    iDestruct (object_lookup with "Hs Hd") as %Hd. iPureIntro. by exists d, bases.
  Qed.

  Lemma payload_class_valid w err family :
    builder_runtime w err -∗ ⌜is_class (sequence_heap w) (class family)⌝.
  Proof.
    iIntros "H". iDestruct "H" as (rs) "(Hs & _ & Hl & Ht & _)".
    destruct family; [by iApply (class_ticket_valid with "Hs Hl")|by iApply (class_ticket_valid with "Hs Ht")].
  Qed.

  Lemma error_reserve_live w err e :
    e ∈ reserve_ids -> builder_runtime w err -∗ ⌜live (sequence_heap w) e⌝.
  Proof.
    iIntros (He) "H". iDestruct "H" as (rs) "(Hs & _ & _ & _ & Hr)".
    iDestruct (big_sepL_elem_of with "Hr") as "He"; first exact He.
    by iApply (sequence_root_live with "Hs He").
  Qed.

  Lemma run_builder_error w e :
    e ∈ reserve_ids -> builder_runtime w None -∗
    run (graph_raise γ ρ) (Some e) (λ _, builder_runtime w (Some e)).
  Proof.
    iIntros (He) "Hw". iDestruct (error_reserve_live w None e He with "Hw") as %Hlive.
    iEval (rewrite builder_graph) in "Hw".
    iPoseProof (graph_raise_spec γ ρ sequence_heap sequence_extra w None e Hlive with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". by rewrite builder_graph.
  Qed.

  Lemma run_build_failure w why :
    builder_runtime w None -∗
    run (graph_raise γ ρ) (Some (build_fault policy why))
      (λ _, builder_runtime w (Some (build_fault policy why))).
  Proof.
    apply run_builder_error. rewrite /reserve_ids elem_of_app. left.
    simpl. destruct why; rewrite !elem_of_cons; auto.
  Qed.

  Lemma run_builder_drop w err (obj : option Id) :
    indicator_root γ id obj -∗ builder_runtime w err -∗
    run (graph_drop γ) obj (λ _, builder_runtime w err).
  Proof.
    iIntros "Hx Hw". destruct obj as [x|]; last done.
    iDestruct "Hw" as (rs) "((%Hc & Hs & Hm) & Hr)".
    iApply (run_drop γ _ _ x _ with "Hs Hx"). iIntros "Hs". iExists _. by iFrame.
  Qed.

  Lemma builder_publish :
    ⊢ publish (builder_model policy) builder_runtime (graph_handle γ) private_payload.
  Proof.
    exact (publish_root (builder_effects policy) γ η (λ p x : Id, ⌜p = x⌝)%I builder_rest).
  Qed.
End Builders.
