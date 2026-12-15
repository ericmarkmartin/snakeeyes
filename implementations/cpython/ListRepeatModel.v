From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects Indexed Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.

Local Open Scope Z_scope.

Section Products.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable limit : Z.
  Variable empty : Id.
  Variable other : sequence_ops (sequence_world Id) Id E.
  Implicit Types (w : sequence_world Id) (x : Id) (header : sequence_header Id)
    (items : list Id) (n : Z).

  Local Notation ops := (product_ops effects limit empty other).

  Lemma unchanged_row w x header phase :
    consistent w -> payloads w !! x = Some (header, phase) ->
    put_payload w x header phase = w.
  Proof.
    intros Hconsistent Hrow. have Hx := Hconsistent _ _ _ Hrow.
    rewrite /put_payload !insert_id; try done. by destruct w.
  Qed.

  Lemma repeat_same w x header items n :
    consistent w -> payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    (items = [] ∨ n = 1) ->
    combine_sequence ops InPlace x (RepeatBy n) w (Returned x) w.
  Proof.
    intros Hconsistent Hrow Hcls Hsame.
    have Hfamily : product_family effects w x (RepeatBy n) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    have Hcombined : combined w ListPayload x (RepeatBy n) items.
    { exists items. split; first by exists header. simpl. destruct Hsame as [-> | ->].
      - apply symmetry, length_zero_iff_nil. rewrite /repeat_items copies_length /=. lia.
      - by rewrite /repeat_items /= app_nil_r. }
    rewrite (dispatch_product _ _ _ _ _ _ _ _ _ _ _ Hfamily).
    exists items. split; first done. split.
    - have Hempty := empty_stored effects w ListPayload x items (ex_intro _ header Hrow).
      simpl. rewrite Hempty. destruct Hsame as [-> | ->]; simpl; [by rewrite Bool.andb_false_r|done].
    - split; first done. exists header, items, items. split; first done. split; first done.
      rewrite (unchanged_row _ _ _ _ Hconsistent Hrow). destruct (n <=? 0) eqn:Hn; last done.
      apply Z.leb_le in Hn. destruct Hsame as [-> | ->]; [constructor|lia].
  Qed.

  Lemma repeat_resize_error w x header items n err :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    items ≠ [] -> 1 < n -> on_build_error effects AllocationFailed w err w ->
    combine_sequence ops InPlace x (RepeatBy n) w (Raised err) w.
  Proof.
    intros Hrow Hcls Hitems Hn Herr.
    have Hfamily : product_family effects w x (RepeatBy n) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    rewrite (dispatch_product _ _ _ _ _ _ _ _ _ _ _ Hfamily).
    exists (repeat_items n items). split.
    - exists items. split; [by exists header|done].
    - split; last done. simpl. rewrite (proj2 (Z.ltb_lt _ _) Hn).
      rewrite (empty_stored effects w ListPayload x items (ex_intro _ header Hrow)).
      by destruct items.
  Qed.

  Lemma repeat_extended w x header items n :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    1 < n -> Z.of_nat (length items) * n ≤ limit ->
    combine_sequence ops InPlace x (RepeatBy n) w (Returned x)
      (put_payload w x header (Published ListPayload (repeat_items n items))).
  Proof.
    intros Hrow Hcls Hn Hfit.
    have Hfamily : product_family effects w x (RepeatBy n) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    rewrite (dispatch_product _ _ _ _ _ _ _ _ _ _ _ Hfamily).
    have Hcombined : combined w ListPayload x (RepeatBy n) (repeat_items n items).
    { exists items. split; [by exists header|done]. }
    exists (repeat_items n items). split; first done. split.
    - intros _. rewrite repeat_size Z.max_l; nia.
    - split; first done. exists header, items, (repeat_items n items).
      split; first done. split; first done. by rewrite (proj2 (Z.leb_gt n 0) ltac:(lia)).
  Qed.
End Products.
