From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Length Truth Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences TruthTest.

(* There are two levels of dispatch. The outer method may read
   the primitive stored count, then clear a list. Other receivers
   in this profile have no length slot. They default to true on a
   truth test and raise the reserved error on an explicit length. *)
Section Profile.
  Context `{Countable Id}.
  Implicit Types (x y fault : Id) (w : sequence_state Id) (items : list Id)
    (hd : sequence_header Id).

  Definition drain_input x hd w items :=
    consistent (storage w) ∧
    payloads (storage w) !! x = Some (hd,Published ListPayload items) ∧
    slots w !! sequence_class hd = Some StoredLength.

  Definition drain_count limit fault items := checked_length limit fault (length items).
  Definition drain_after {A} x hd w (out : api_result A Id) :=
    match out with Returned _ => clear_payload w x hd | Raised _ => w end.

  Definition draining_step limit fault x hd w items out after :=
    out = drain_count limit fault items ∧ after = drain_after x hd w out.

  Context {Slot F : Type}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Local Notation count := (drain_count (maximum m) fault).
  Local Notation next := (drain_after x hd).
  Local Notation lookup := (lookup_length m).

  Definition count_slots w y : option Slot * option Slot := (None,lookup w y).
  Definition no_boolean_method (_ : Slot) : runtime_action (sequence_state Id) Id bool :=
    λ _ _ _ _, False.
  Definition count_question := ask_truth count_slots no_boolean_method (invoke_length m).

  (* Only the selected method has to implement the draining effect.
     The method need not have the same slot identity in every world. *)
  Record reads_then_clears : Prop := {
    drain_installed : ∀ w items, drain_input x hd w items ->
      ∃ k, lookup w x = Some k ∧
        ∀ out after, invoke_length m k x w out after <->
          draining_step (maximum m) fault x hd w items out after;
    drain_absent : ∀ w items y, drain_input x hd w items -> y ≠ x ->
      lookup w y = None ∧ ∀ e after, missing_length m y w e after <-> e = fault ∧ after = w
  }.

  Hypothesis profile : reads_then_clears.
  Variable w : sequence_state Id.
  Variable items : list Id.
  Hypothesis source : drain_input x hd w items.

  Lemma draining_size out after :
    size_action m x w out after <->
      draining_step (maximum m) fault x hd w items out after.
  Proof.
    destruct (drain_installed profile w items source) as (k & Hlookup & Hcall).
    rewrite -(Hcall out after). split.
    - by apply (known_slot Hlookup).
    - intros Hstep. by eapply Dispatch.
  Qed.

  Lemma draining_truth out after :
    count_question tt x w out after <->
      out = length_truth (count items) ∧ after = next w (count items).
  Proof.
    destruct (drain_installed profile w items source) as (k & Hlookup & Hcall).
    have Hr : select_truth (count_slots w x) = LengthSlot k by rewrite /count_slots Hlookup.
    rewrite /count_question /ask_truth
      (count_edge count_slots no_boolean_method (invoke_length m) x w k _ _ Hr).
    split.
    - intros (r & Ha & ->). apply Hcall in Ha as [-> ->]. done.
    - intros [-> ->]. exists (count items). split; last done. by apply Hcall.
  Qed.

  Lemma other_size y out after :
    y ≠ x -> (size_action m y w out after <-> out = Raised fault ∧ after = w).
  Proof.
    intros Hne. destruct (drain_absent profile w items y source Hne) as [Hlookup Hmissing].
    split.
    - intros Hstep. destruct (missing_slot Hlookup Hstep) as (e & -> & He).
      by apply Hmissing in He as [-> ->].
    - intros [-> ->]. apply Missing; first done. by apply Hmissing.
  Qed.

  Lemma other_truth y out after :
    y ≠ x -> (count_question tt y w out after <-> out = Returned true ∧ after = w).
  Proof.
    intros Hne. destruct (drain_absent profile w items y source Hne) as [Hlookup _].
    apply default_edge. by rewrite /count_slots Hlookup.
  Qed.

  Lemma cleared_input : drain_input x hd (clear_payload w x hd) [].
  Proof.
    destruct source as (Hok & _ & Hslot). split; first by apply put_consistent.
    split; last done. apply lookup_insert_eq.
  Qed.
End Profile.
