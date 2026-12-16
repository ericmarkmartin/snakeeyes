From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences SlotProgram PopObserved
  PopPositionCases.

(* Tie the result of an installed method to its own named execution
   and the scalar conversion at the boundary. The body has a separate
   cost from the dispatch step in the calling frame. *)
Section Method.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Implicit Types (w : sequence_state Id) (x : Id) (k : length_slot).

  Definition selected_method w x k answer :=
    let raw := raw_length limit fault k x w in
    effective_slot w x = Some k ∧
    slot_trace limit fault k x w raw w 3 ∧
    length_result (convert_scalar limit fault raw) = answer.

  Lemma method_exact w x k :
    effective_slot w x = Some k ->
    selected_method w x k (length_result (inspect_length limit fault w x)).
  Proof.
    intros Hslot. split; first done. split.
    - exact (proj1 (slot_computes limit fault w x k Hslot)).
    - by rewrite (convert_slot limit fault w x k Hslot) /inspect_length Hslot.
  Qed.

  Lemma method_published w x hd rows k :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (hd,Published ListPayload rows) ->
    slots w !! sequence_class hd = Some k ->
    selected_method w x k (row_length limit fault (slots w) hd rows).
  Proof.
    intros Hvalid Hrow Hslot.
    have Hcurrent : current_list w x hd rows by split; [done|by eapply Hvalid].
    rewrite -(inspect_row limit fault w x hd rows Hcurrent).
    apply method_exact. destruct (class_from_payload w x hd ListPayload rows Hvalid Hrow)
      as (d & Hd & Hclass).
    by rewrite /effective_slot Hd Hclass.
  Qed.

  (* An installed failure is witnessed by a raising body. Neither
     the missing-slot case nor numeric overflow satisfies this fact. *)
  Lemma raising_method w x :
    selected_method w x RaisingLength (Raised fault) <->
    effective_slot w x = Some RaisingLength.
  Proof.
    split; first by intros [Hslot _]. intros Hslot.
    have Hbody := method_exact w x _ Hslot. by rewrite /inspect_length Hslot in Hbody.
  Qed.

  Variable x y : Id.
  Variable hd target : sequence_header Id.
  Variable pre post contents : list Id.
  Variable w : sequence_world Id.
  Variable methods : gmap Id length_slot.
  Local Notation chosen := (selected_row x y hd target pre post contents).
  Local Notation final := (SequenceState (changed_world x hd pre post w) methods).

  Corollary method_after_pop k :
    consistent w ->
    (x ≠ y -> payloads w !! y = Some (target,Published ListPayload contents)) ->
    methods !! sequence_class chosen.1 = Some k ->
    selected_method final y k (row_length limit fault methods chosen.1 chosen.2).
  Proof.
    intros Hvalid Hother Hslot.
    apply (method_published final y chosen.1 chosen.2 k); last done.
    - by apply put_consistent.
    - by apply selected_payload.
  Qed.
End Method.
