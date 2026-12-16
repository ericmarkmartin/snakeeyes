From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth Condition.
Local Open Scope Z_scope.

Section Guarded.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable reported : length_value m.
  Variable enabled : queue_state Id -> Id -> bool.
  Local Notation test := (AppendTruth.test cfg profile m reported enabled).
  Local Notation size := (AppendLength.size cfg profile m reported ObjectSize).
  Local Notation growth w x xs := (admit_size profile w x (S (length xs))).
  Local Notation grown w x h xs := (edit w x h (xs ++ [x])).
  Local Notation fault := (memory cfg).
  Implicit Types (w : queue_state Id) (x : Id) (h : sequence_header Id) (xs : list Id).

  Definition action b := Condition.guarded (test b) size.

  Lemma false_branch w x h xs :
    subclass cfg w x h xs -> enabled w x = true -> growth w x xs = true ->
    effect_at (action false x) w (Returned 0) (grown w x h xs).
  Proof.
    intros Hsub Hb Hg. have Htest := by_status cfg profile m reported enabled false
      w x h xs Hsub Hb. rewrite Hg in Htest.
    exact (skipped _ _ _ _ _ Htest).
  Qed.

  Lemma refused b w x h xs :
    subclass cfg w x h xs -> enabled w x = true -> growth w x xs = false ->
    effect_at (action b x) w (Raised fault) w.
  Proof.
    intros Hsub Hb Hg. have Htest := by_status cfg profile m reported enabled b
      w x h xs Hsub Hb. rewrite Hg in Htest.
    exact (Condition.failed _ _ _ _ _ _ Htest).
  Qed.

  (* The length slot decides whether it can grow the list again
     using the new state and the new number of slots. *)
  Lemma true_branch w x h xs :
    subclass cfg w x h xs -> enabled w x = true -> growth w x xs = true ->
    let mid := grown w x h xs in
    let ok := growth mid x (xs ++ [x]) in
    effect_at (action true x) w
      (if ok then Returned (length_Z reported) else Raised fault)
      (if ok then grown mid x h (xs ++ [x]) else mid).
  Proof.
    intros Hsub Hb Hg mid ok.
    have Htest := by_status cfg profile m reported enabled true w x h xs Hsub Hb.
    rewrite Hg in Htest.
    have Hnext := subclass_edit cfg w x h xs (xs ++ [x]) Hsub.
    have Hsize := size_at cfg profile m reported ObjectSize mid x h (xs ++ [x]) Hnext
      ltac:(discriminate).
    have Hguard := Condition.taken (test true) size x w mid _ _ Htest Hsize.
    unfold ok. by destruct (growth mid x (xs ++ [x])).
  Qed.

  Lemma inherited_empty w x h :
    subclass cfg w x h [] -> enabled w x = false ->
    effect_at (action false x) w (Returned 0) w.
  Proof.
    intros Hsub Hb.
    have Hfit : 0 <= m.
    { have Hrange := Ssize.ssize_range (length_ssize reported).
      have Hnonnegative := length_nonnegative m reported. lia. }
    have Htest := by_storage cfg profile m reported enabled w x h [] Hsub Hb Hfit.
    exact (skipped _ _ _ _ _ Htest).
  Qed.

  Lemma inherited_nonempty w x h xs :
    subclass cfg w x h xs -> enabled w x = false -> 0 < Z.of_nat (length xs) <= m ->
    effect_at (action false x) w
      (if growth w x xs then Returned (length_Z reported) else Raised fault)
      (if growth w x xs then grown w x h xs else w).
  Proof.
    intros Hsub Hb Hfit.
    have Htest := by_storage cfg profile m reported enabled w x h xs Hsub Hb (proj2 Hfit).
    have Hpositive : negb (Nat.eqb (length xs) 0) = true by destruct (length xs); [lia|done].
    rewrite Hpositive in Htest.
    have Hsize := size_at cfg profile m reported ObjectSize w x h xs Hsub ltac:(discriminate).
    have Hguard := Condition.taken (test false) size x w w _ _ Htest Hsize.
    by destruct (growth w x xs).
  Qed.
End Guarded.
