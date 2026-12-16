From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  Length ContainerSize Indexed IndexDispatch SequenceStorage GraphTuple HintExample GraphCollection
  GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize
  Truth GraphTruth AppendLength AppendTruth Condition.
Local Open Scope Z_scope.

(* A size budget is useful for deterministic examples. A real allocator
   can refuse a growth request even when the resulting size fits. Keep
   that choice nondeterministic, and constrain the possible exceptions
   independently from the identity of the list and the return value. *)
Section Append.
  Context `{Countable Id}.
  Local Notation state := (queue_state Id).
  Variable failure : state -> Id -> Prop.
  Implicit Types (w after : state) (x : Id) (h : sequence_header Id) (xs : list Id).
  Local Notation grown w x h xs := (edit w x h (xs ++ [x])).

  Definition reply {A} (value : A) w x h xs (out : api_result A Id) after :=
    (out = Returned value /\ after = grown w x h xs) \/
      (exists e, out = Raised e /\ failure w e /\ after = w).

  Definition append x : effect state unit Id := λ w out after,
    exists h xs, row w x h xs /\ reply tt w x h xs out after.

  Lemma append_exact w x h xs out after :
    row w x h xs -> (append x w out after <-> reply tt w x h xs out after).
  Proof.
    intros Hrow. split; last by intros Hstep; exists h,xs.
    intros (h' & ys & Hy & Hstep). unfold row in Hy. rewrite Hrow in Hy.
    by injection Hy as <- <-.
  Qed.

  Definition respond {A} (value : A) x := chain (append x) (λ _, succeed value).

  Lemma response_exact {A} (value : A) w x h xs out after :
    row w x h xs -> (respond value x w out after <-> reply value w x h xs out after).
  Proof.
    intros Hrow. split.
    - intros (first & mid & Hfirst & Hnext).
      apply (append_exact _ _ _ _ _ _ Hrow) in Hfirst.
      destruct Hfirst as [[-> ->]|(e & -> & Hfail & ->)].
      + by left.
      + right. exists e. by destruct Hnext.
    - intros [[-> ->]|(e & -> & Hfail & ->)].
      + exists (Returned tt), (grown w x h xs). split; last done.
        apply (append_exact _ _ _ _ _ _ Hrow). by left.
      + exists (Raised e), w. split; last done.
        apply (append_exact _ _ _ _ _ _ Hrow). right. by exists e.
  Qed.

  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.

  Lemma budget_refines w x h xs out after :
    row w x h xs -> failure w (memory cfg) ->
    related (AppendLength.append cfg profile x) w out after ->
    append x w out after.
  Proof.
    intros Hrow Hmemory Hstep. apply (append_exact _ _ _ _ _ _ Hrow).
    unfold related in Hstep.
    rewrite (append_at _ _ _ _ _ _ Hrow) in Hstep.
    destruct (admit_size profile w x (S (length xs))); destruct Hstep as [-> ->].
    - by left.
    - right. by exists (memory cfg).
  Qed.

  Variable m : Z.
  Variable reported : length_value m.
  Variable enabled : state -> Id -> bool.
  Local Notation base := (AppendLength.callbacks cfg profile m reported).
  Local Notation available := SignedScript.available.
  Local Notation mapping := (AppendLength.mapping cfg m).
  Local Notation check := (AppendTruth.has_bool enabled).

  Definition callbacks : sequence_model state Id Id m := {|
    has_seq_length := has_seq_length base;
    seq_length := respond reported;
    has_action := has_action base;
    missing_action := missing_action base;
    read_item := read_item base;
    write_item := write_item base
  |}.
  Definition size := GraphSize.size cfg m callbacks available mapping.
  Definition test := GraphTruth.truth cfg m callbacks available mapping
    (λ _, None) check (respond false).
  Definition guard := Condition.guarded test (size ObjectSize).

  Lemma measure w x h xs out after :
    subclass cfg w x h xs ->
    (size ObjectSize x w out after <-> reply reported w x h xs out after).
  Proof.
    intros Hsub. have Hlookup : GraphSize.lookup cfg m callbacks available ObjectSize w x =
        Some SequenceMethod := proj1 (selection cfg profile m reported _ _ _ _ Hsub).
    rewrite /size (selected _ _ _ _ _ _ _ _ _ _ _ Hlookup).
    exact (response_exact _ _ _ _ _ _ _ (proj1 Hsub)).
  Qed.

  Lemma status w x h xs out after :
    subclass cfg w x h xs -> enabled w x = true ->
    (test x w out after <-> reply false w x h xs out after).
  Proof.
    intros Hsub Hb. have Hroute := route cfg profile m reported enabled _ _ _ _ Hsub.
    rewrite Hb in Hroute.
    rewrite /test (GraphTruth.by_boolean cfg m callbacks available mapping
      (λ _, None) check (respond false) Predicate w x out after Hroute).
    exact (response_exact _ _ _ _ _ _ _ (proj1 Hsub)).
  Qed.

  Lemma inherited w x h xs :
    subclass cfg w x h xs -> enabled w x = false -> Z.of_nat (length xs) <= m ->
    effect_at (test x) w (Returned (negb (Nat.eqb (length xs) 0))) w.
  Proof.
    intros Hsub Hb Hbound. have Hroute := route cfg profile m reported enabled _ _ _ _ Hsub.
    rewrite Hb in Hroute.
    have Hlookup : GraphSize.lookup cfg m callbacks available MappingSize w x =
        Some MappingMethod := proj2 (proj2 (selection cfg profile m reported _ _ _ _ Hsub)).
    have Hmapping : effect_at (size MappingSize x) w (measured cfg m xs) w.
    { intros out last. rewrite /size (selected _ _ _ _ _ _ _ _ _ _ _ Hlookup).
      have Hbase := mapping_at cfg profile m reported _ _ _ _ Hsub out last.
      rewrite /AppendLength.size (selected _ _ _ _ _ _ _ _ _ _ _
        (proj2 (proj2 (selection cfg profile m reported _ _ _ _ Hsub)))) in Hbase.
      exact Hbase. }
    have Hrun := GraphTruth.by_count cfg m callbacks available mapping (λ _, None) check
      (respond false) MappingSize w x _ w Hroute Hmapping.
    destruct (count_fits cfg m xs Hbound) as (n & Hn & Hcount).
    rewrite Hn /length_truth Hcount in Hrun. by destruct (length xs).
  Qed.

  Lemma skipped_guard w x h xs out after :
    subclass cfg w x h xs -> enabled w x = true ->
    (guard x w out after <-> reply 0 w x h xs out after).
  Proof.
    intros Hsub Hb. rewrite /guard guarded_exact. split.
    - intros (r & mid & Hask & Hnext).
      apply (status _ _ _ _ _ _ Hsub Hb) in Hask.
      destruct Hask as [[-> ->]|(e & -> & He & ->)].
      + by left.
      + right. exists e. by destruct Hnext.
    - intros [[-> ->]|(e & -> & He & ->)].
      + exists (Returned false), (grown w x h xs). split; last done.
        apply (status _ _ _ _ _ _ Hsub Hb). by left.
      + exists (Raised e), w. split; last done.
        apply (status _ _ _ _ _ _ Hsub Hb). right. by exists e.
  Qed.

  Lemma taken_guard w x h xs out after :
    subclass cfg w x h xs -> enabled w x = false -> 0 < Z.of_nat (length xs) <= m ->
    (guard x w out after <-> reply (length_Z reported) w x h xs out after).
  Proof.
    intros Hsub Hb Hfit.
    have Htest := inherited w x h xs Hsub Hb (proj2 Hfit).
    have Hnz : negb (Nat.eqb (length xs) 0) = true by destruct (length xs); [lia|done].
    rewrite Hnz in Htest. rewrite /guard /guarded (chain_at _ _ true w w Htest) read_count_exact.
    split.
    - intros (r & Hanswer & ->). apply (measure _ _ _ _ _ _ Hsub) in Hanswer.
      destruct Hanswer as [[-> ->]|(e & -> & He & ->)].
      + by left.
      + right. by exists e.
    - intros [[-> ->]|(e & -> & He & ->)].
      + exists (Returned reported). split; last done. apply (measure _ _ _ _ _ _ Hsub). by left.
      + exists (Raised e). split; last done. apply (measure _ _ _ _ _ _ Hsub).
        right. by exists e.
  Qed.

  Lemma select_status how y w x h xs out after :
    subclass cfg w x h xs -> enabled w x = true ->
    (operand test how x y w out after <-> reply (pick how x y false) w x h xs out after).
  Proof.
    intros Hsub Hb. rewrite operand_exact. split.
    - intros (r & Hask & ->). apply (status _ _ _ _ _ _ Hsub Hb) in Hask.
      destruct Hask as [[-> ->]|(e & -> & He & ->)].
      + by left.
      + right. by exists e.
    - intros [[-> ->]|(e & -> & He & ->)].
      + exists (Returned false). split; last done. apply (status _ _ _ _ _ _ Hsub Hb). by left.
      + exists (Raised e). split; last done. apply (status _ _ _ _ _ _ Hsub Hb).
        right. by exists e.
  Qed.
End Append.
