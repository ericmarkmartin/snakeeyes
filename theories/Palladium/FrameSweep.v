From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing SequenceStorage.
From SnakeEyes.Iris Require Import Ownership Collection Tracing RootList SequenceStorage.
From SnakeEyes.Palladium Require Import Sequences.

(* An optional collector boundary. The sequence table is unchanged in
   this profile, so every payload owner must itself be protected. *)
Section Sweep.
  Context `{Countable Id}.
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id) (xs : list Id).

  Definition collected w rs :=
    SequenceWorld (sweep (sequence_heap w) rs) (payloads w).

  Definition collect_state (w : sequence_state Id) rs :=
    SequenceState (collected (storage w) rs) (slots w).

  Definition protected_payloads w xs :=
    ∀ x entry, payloads w !! x = Some entry -> x ∈ xs.

  Lemma collected_consistent w rs xs :
    consistent w -> heap_closed (sequence_heap w) -> rooted (sequence_heap w) rs ->
    list_to_set_disj xs ⊆ rs -> protected_payloads w xs -> consistent (collected w rs).
  Proof.
    intros Hvalid Hclosed Hroot Hsub Hprotected x header phase Hrow.
    apply sweep_record. split; first by eapply Hvalid.
    apply (mark_exact _ _ Hclosed Hroot), ReachRoot.
    have Hin := Hprotected x _ Hrow. rewrite -elem_of_list_to_set_disj in Hin.
    by multiset_solver.
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  (* The binding must supply the full facts for retired records.
     Survivor permissions, such as published list storage, can frame
     across the update. Extra roots outside the frame are permitted. *)
  Theorem sweep_frame γ η w rs xs :
    protected_payloads w xs ->
    sequence_store γ η w rs -∗ list_roots γ xs -∗
    group_facts γ (candidates (sequence_heap w) rs) ==∗
    sequence_store γ η (collected w rs) rs ∗ list_roots γ xs ∗
    retired_facts γ (candidates (sequence_heap w) rs) ∗
    ⌜Forall (live (sweep (sequence_heap w) rs)) xs⌝.
  Proof.
    iIntros (Hprotected) "(%Hvalid & Hs & Hpayloads) Hlocals Hfacts".
    iDestruct (trace_valid with "Hs") as %[Hclosed Hroot].
    iDestruct (list_roots_included with "Hs Hlocals") as %Hsub.
    iMod (trace_collect with "Hs Hfacts") as "(Hs & Hdead & _)".
    iDestruct (list_roots_live with "Hs Hlocals") as %Hlive.
    iModIntro. iFrame "Hlocals Hdead". iSplit; last done.
    rewrite /sequence_store. iFrame "Hs Hpayloads". iPureIntro.
    exact (collected_consistent w rs xs Hvalid Hclosed Hroot Hsub Hprotected).
  Qed.
End Sweep.
