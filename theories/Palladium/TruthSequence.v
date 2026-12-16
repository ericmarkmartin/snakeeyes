From Stdlib Require Import Bool ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Length Truth Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Decision TruthTest.

(* A selected boolean method calls a hook on the receiver. A normal
   return from the hook produces a known boolean or raises the reserved
   fault. An exception from the hook propagates immediately. *)
Record boolean_method := BooleanMethod {
  behavior : hook;
  answer : option bool
}.
Definition test_slot := (boolean_method + length_slot)%type.
Definition finish_boolean {Id} (fault : Id) (b : option bool) (r : api_result unit Id) :=
  match r with
  | Returned _ => match b with Some v => Returned v | None => Raised fault end
  | Raised e => Raised e
  end.

Section Sequence.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable methods : gmap Id boolean_method.
  Local Notation world := (sequence_state Id).
  Implicit Types (x : Id) (w : world).

  (* This profile keeps the boolean methods fixed. A hook can replace
     the length method. In this profile only, the effective truth-length
     and ordinary length slots agree. *)
  Definition bool_lookup w x :=
    match objects w !! x with
    | Some (Some d) => methods !! class_id d
    | _ => None
    end.

  Definition truth_slots w x : option test_slot * option test_slot :=
    (inl <$> bool_lookup w x, inr <$> effective_slot w x).

  Definition run_boolean (method : boolean_method) : runtime_action world Id bool :=
    λ x w out after, ∃ r, hook_action fault (behavior method) x w r after ∧
      out = finish_boolean fault (answer method) r.

  Definition test_method (s : test_slot) : runtime_action world Id bool :=
    match s with
    | inl method => run_boolean method
    | inr _ => λ _ _ _ _, False
    end.

  Definition count_method (s : test_slot) : runtime_action world Id (length_value limit) :=
    match s with
    | inr k => invoke_length (sequence_model limit fault) k
    | inl _ => λ _ _ _ _, False
    end.

  Definition question := ask_truth truth_slots test_method count_method.

  Lemma boolean_selected x w method out after :
    bool_lookup w x = Some method ->
    (question tt x w out after <-> run_boolean method x w out after).
  Proof.
    intros Hmethod. apply (bool_edge truth_slots test_method count_method x w (inl method)).
    by rewrite /truth_slots Hmethod.
  Qed.

  Definition fallback w x :=
    match effective_slot w x with
    | None => Returned true
    | Some k => length_truth (slot_result limit fault k x w)
    end.

  Lemma fallback_selected x w out after :
    bool_lookup w x = None ->
    (question tt x w out after <-> out = fallback w x ∧ after = w).
  Proof.
    intros Hnone. unfold question, ask_truth, fallback.
    destruct (effective_slot w x) as [k|] eqn:Hk.
    - have Hr : select_truth (truth_slots w x) = LengthSlot (inr k)
        by rewrite /truth_slots Hnone Hk.
      rewrite (count_edge _ _ _ _ _ _ _ _ Hr).
      split.
      + by intros (r & [-> ->] & ->).
      + intros [-> ->]. by eexists.
    - apply default_edge. by rewrite /truth_slots Hnone Hk.
  Qed.

  Lemma sequence_route w x hd family items :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (hd,Published family items) ->
    bool_lookup w x = methods !! sequence_class hd ∧
      effective_slot w x = slots w !! sequence_class hd.
  Proof.
    intros Hvalid Hrow.
    destruct (class_from_payload w x hd family items Hvalid Hrow) as (d & Hd & Hclass).
    by rewrite /bool_lookup /effective_slot Hd Hclass.
  Qed.
End Sequence.
