From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Resources Typing Sequences Length Framing.
From SnakeEyes.Iris Require Import RootList.
From SnakeEyes.Palladium Require Import PopMeasurement RelativeIndex PopWorld.

Section Initial.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable methods : gmap Id length_slot.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Local Notation row hd xs := (hd,Published ListPayload xs).
  Local Notation valid z hd xs := (object_at h z (sequence_record hd (Published ListPayload xs))).

  (* [contents] describes a different returned list. It is ignored
     when the selected cell is the receiver itself. *)
  Definition nested_start :=
    SequenceState
      (SequenceWorld h (if decide (x = y) then {[x := row header items]}
        else {[x := row header items; y := row target contents]}))
      methods.

  Lemma outer_start :
    published_row header ListPayload items x nested_start.
  Proof.
    rewrite /published_row /nested_start /=.
    case_decide; first by rewrite lookup_singleton_eq. by rewrite lookup_insert_eq.
  Qed.

  Lemma nested_other : x ≠ y ->
    payloads (storage nested_start) !! y = Some (row target contents).
  Proof.
    intros Hne. rewrite /nested_start /= decide_False; last done.
    by rewrite lookup_insert_ne // lookup_singleton_eq.
  Qed.

  Lemma nested_consistent :
    valid x header items -> (x ≠ y -> valid y target contents) -> consistent (storage nested_start).
  Proof.
    intros Hx Hy z hd phase. rewrite /nested_start /=.
    destruct (decide (x = y)) as [Heq|Hne].
    - rewrite lookup_singleton_Some. by intros [-> [= <- <-]].
    - rewrite lookup_insert_Some lookup_singleton_Some.
      by intros [[-> [= <- <-]] | [_ [-> [= <- <-]]]]; [ |apply Hy].
  Qed.

  Variable fault : Id.
  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Local Notation saved γ η := (other_payload γ η x y target contents).
  Local Notation source γ η := (initial γ η x header ListPayload items None).

  (* Start with exactly one local root, even when the evidence
     includes a separate stored target. *)
  Theorem bootstrap_nested :
    heap_closed h -> valid x header items -> (x ≠ y -> valid y target contents) ->
    live h fault ->
    ⊢ |==> ∃ γ η,
      list_roots γ [x] ∗ graph_runtime objects γ id (sequence_extra fault γ η) nested_start None ∗
      evidence (with_resource (saved γ η) (source γ η)) nested_start.
  Proof.
    intros Hclosed Hx Hy Hfault.
    apply (bootstrap_world (storage nested_start) methods x y header target items contents
      fault Σ Hclosed (nested_consistent Hx Hy) outer_start nested_other Hfault).
  Qed.
End Initial.
