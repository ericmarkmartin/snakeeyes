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

  Lemma self_combined w x items :
    combined w ListPayload x (RepeatBy 2) items <->
    combined w ListPayload x (ConcatWith x) items.
  Proof.
    split.
    - intros (xs & Hxs & ->). exists xs. split; first done. exists xs.
      split; first done. by rewrite /repeat_items /= app_nil_r.
    - intros (xs & Hxs & ys & Hys & ->). exists xs. split; first done.
      by rewrite /repeat_items /= app_nil_r (stored_agree _ _ _ _ _ Hxs Hys).
  Qed.

  Lemma self_change w x after :
    inplace_product effects x (RepeatBy 2) w after <->
    inplace_product effects x (ConcatWith x) w after.
  Proof.
    split; intros (header & old & items & Hrow & Hvalues & Hafter).
    all: exists header, old, items; split; first done.
    - split; last done. by apply self_combined.
    - split; last done. by apply self_combined.
  Qed.

  (* CPython routes self-extension to the locked in-place repetition
     routine. This equivalence covers the allocation error branch too. *)
  Lemma self_concat w x header items out after :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    combine_sequence ops InPlace x (RepeatBy 2) w out after <->
    combine_sequence ops InPlace x (ConcatWith x) w out after.
  Proof.
    intros Hrow Hcls.
    have Hrepeat : product_family effects w x (RepeatBy 2) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    have Hconcat : product_family effects w x (ConcatWith x) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    rewrite (dispatch_product _ _ _ _ _ _ _ _ _ _ _ Hrepeat)
      (dispatch_product _ _ _ _ _ _ _ _ _ _ _ Hconcat).
    split; intros (values & Hvalues & Hresult); exists values; split.
    - by apply self_combined.
    - destruct out as [y|err]; last done. destruct Hresult as [Hsize [-> Hafter]].
      split; first done. split; first done. by apply self_change.
    - by apply self_combined.
    - destruct out as [y|err]; last done. destruct Hresult as [Hsize [-> Hafter]].
      split; first done. split; first done. by apply self_change.
  Qed.

  Lemma concat_outcome w x y hx hy xs ys out after :
    payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published ListPayload ys) ->
    sequence_class hx = family_class effects ListPayload ->
    sequence_class hy = family_class effects ListPayload ->
    combine_sequence ops InPlace x (ConcatWith y) w out after <->
    match out with
    | Returned z =>
        z = x ∧ after = put_payload w x hx (Published ListPayload (xs ++ ys)) ∧
        (ys ≠ [] -> Z.of_nat (length (xs ++ ys)) ≤ limit)
    | Raised err => ys ≠ [] ∧ on_build_error effects AllocationFailed w err after
    end.
  Proof.
    intros Hx Hy Hcls Hother.
    have X : exact_family effects w x = Some ListPayload.
    { by rewrite /exact_family Hx bool_decide_true. }
    have Y : exact_family effects w y = Some ListPayload.
    { by rewrite /exact_family Hy bool_decide_true. }
    have Hfamily : product_family effects w x (ConcatWith y) = Some ListPayload.
    { by rewrite /product_family X Y. }
    have Hinput : combined w ListPayload x (ConcatWith y) (xs ++ ys).
    { exists xs. split; first by exists hx. exists ys. split; [by exists hy|done]. }
    have Hspace : needs_space UpdateList x (ConcatWith y) w = true <-> ys ≠ [].
    { simpl. rewrite (empty_stored effects w ListPayload y ys (ex_intro _ hy Hy)).
      destruct ys; simpl; naive_solver. }
    rewrite (dispatch_product _ _ _ _ _ _ _ _ _ _ _ Hfamily).
    split.
    - intros (values & Hvalues & Hresult).
      rewrite (combined_unique _ _ _ _ _ _ Hvalues Hinput) in Hresult.
      destruct out as [z|err].
      + destruct Hresult as [Hlimit [-> (h & before & result & Hrow & Hdata & Hafter)]].
        rewrite (combined_unique _ _ _ _ _ _ Hdata Hinput) in Hafter.
        rewrite Hx in Hrow. injection Hrow as <- <-. split; first done.
        split; first done. intros Hnonempty. apply Hlimit. by apply Hspace.
      + destruct Hresult as [Hneeded Hfailure]. split; [by apply Hspace|done].
    - intros Hresult. exists (xs ++ ys). split; first done.
      destruct out as [z|err].
      + destruct Hresult as [-> [-> Hlimit]]. split.
        { intros Hneeded. apply Hlimit. by apply Hspace. }
        split; first done. exists hx, xs, (xs ++ ys). by auto.
      + destruct Hresult as [Hneeded Hfailure]. split; [by apply Hspace|done].
  Qed.
End Products.
