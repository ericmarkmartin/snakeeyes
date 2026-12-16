From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength.
Local Open Scope Z_scope.

Section Truth.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable reported : length_value m.
  Local Notation state := (queue_state Id).
  Local Notation sq := (AppendLength.callbacks cfg profile m reported).
  Local Notation available := SignedScript.available.
  Local Notation mapping := (AppendLength.mapping cfg m).
  Local Notation size := (AppendLength.size cfg profile m reported).
  Implicit Types (w : state) (x : Id) (h : sequence_header Id) (xs : list Id).

  (* A subclass can override nb_bool as well as sq_length.
     client_append_box_truth returns the append status directly,
     so a successful append means false. *)
  Variable enabled : state -> Id -> bool.

  Definition has_bool w x := (enabled w x && available w x)%bool.
  Definition predicate := respond cfg profile false.
  Definition slots := GraphTruth.slots cfg m sq available (λ _, None) has_bool.
  Definition test (b : bool) := GraphTruth.truth cfg m sq available mapping
    (λ _, None) has_bool (respond cfg profile b).
  Definition action := test false.

  Lemma route w x h xs :
    subclass cfg w x h xs ->
    select_truth (slots w x) =
      if enabled w x then BoolSlot Predicate else LengthSlot (Via MappingSize).
  Proof.
    intros Hsub. have Hkind := proj2 (unrecognized cfg w x h xs Hsub).
    have Htarget := proj2 (target_exact _ _ _ _) (proj1 Hsub).
    rewrite /slots /GraphTruth.slots /GraphTruth.boolean /GraphTruth.length_route
      /GraphSize.mapping Hkind /has_bool /available Htarget.
    by destruct (enabled w x).
  Qed.

  Local Notation growth w x xs := (admit_size profile w x (S (length xs))).
  Local Notation grown w x h xs := (edit w x h (xs ++ [x])).

  Lemma by_status (b : bool) w x h xs :
    subclass cfg w x h xs -> enabled w x = true ->
    effect_at (test b x) w
      (if growth w x xs then Returned b else Raised (memory cfg))
      (if growth w x xs then grown w x h xs else w).
  Proof.
    intros Hsub Hb. have Hroute := route w x h xs Hsub. rewrite Hb in Hroute.
    intros out after. rewrite /test (GraphTruth.by_boolean cfg m sq available mapping
      (λ _, None) has_bool (respond cfg profile b) Predicate w x out after Hroute).
    exact (response_at cfg profile b w x h xs (proj1 Hsub) out after).
  Qed.

  Lemma by_append w x h xs :
    subclass cfg w x h xs -> enabled w x = true ->
    effect_at (action x) w
      (if growth w x xs then Returned false else Raised (memory cfg))
      (if growth w x xs then grown w x h xs else w).
  Proof. apply by_status. Qed.

  Lemma by_mapping w x h xs :
    subclass cfg w x h xs -> enabled w x = false ->
    effect_at (action x) w (length_truth (measured cfg m xs)) w.
  Proof.
    intros Hsub Hb. have Hroute := route w x h xs Hsub. rewrite Hb in Hroute.
    exact (GraphTruth.by_count cfg m sq available mapping (λ _, None) has_bool predicate
      MappingSize w x (measured cfg m xs) w Hroute
      (mapping_at cfg profile m reported w x h xs Hsub)).
  Qed.

  Lemma by_storage w x h xs :
    subclass cfg w x h xs -> enabled w x = false -> Z.of_nat (length xs) <= m ->
    effect_at (action x) w (Returned (negb (Nat.eqb (length xs) 0))) w.
  Proof.
    intros Hsub Hb Hfit. have Hrun := by_mapping w x h xs Hsub Hb.
    destruct (count_fits cfg m xs Hfit) as (n & Hn & Hcount).
    rewrite Hn /length_truth Hcount in Hrun. by destruct (length xs).
  Qed.

  (* Same two slots on a nonempty list, opposite precedence. The
     object-size call can fail even when the truth test succeeds. *)
  Lemma opposite_priority w x h xs :
    subclass cfg w x h xs -> enabled w x = false ->
    0 < Z.of_nat (length xs) <= m -> growth w x xs = false ->
    effect_at (action x) w (Returned true) w /\
      effect_at (size ObjectSize x) w (Raised (memory cfg)) w.
  Proof.
    intros Hsub Hb Hfit Hfail.
    have Htruth := by_storage w x h xs Hsub Hb (proj2 Hfit).
    have Hlen := size_at cfg profile m reported ObjectSize w x h xs Hsub ltac:(discriminate).
    rewrite Hfail in Hlen. split; last done. destruct (length xs); [lia|done].
  Qed.
End Truth.
