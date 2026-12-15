From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Sequence
  IteratorAcquisition ListConversion.

Section Existing.
  Context {W O E : Type}.
  Variable m : sequence_ops W O E.
  Definition explain msg (_ : O) := replace_error m msg.

  (* A decomposition of the existing FastNotIterable, FastError and
     FastIter cases. Only the first acquisition enters the filter. *)
  Lemma split_slow x msg w out after :
    fast_slow m x msg w out after <->
    chain (checked_get (acquire m) (type_error m) (explain msg) x)
      (to_list_and_release m) w out after /\
    match out with Returned y => exact m ListPayload after y = true | Raised _ => True end.
  Proof.
    split.
    - intros H. destruct H as [e mid replacement last Hget Htype Hd
        |e last Hget Htype|it mid r last Hget Hlist Hshape].
      + split; last done. apply chain_raised. left. apply checked_raised.
        right. by exists e,mid.
      + split; last done. apply chain_raised. left. apply checked_raised. by left.
      + split; last done. exists (Returned it),mid. split; last done. by apply checked_returned.
    - intros [([it|e] & mid & Hget & Hnext) Hshape].
      + apply checked_returned in Hget. exact (FastIter m x msg w it mid out after Hget Hnext Hshape).
      + destruct Hnext as [-> ->].
        apply checked_raised in Hget as [[Hget Htype]|(old & before & Hget & Htype & Hnew)].
        * by apply FastError.
        * exact (FastNotIterable m x msg w old before e mid Hget Htype Hnew).
  Qed.
End Existing.

Section Conversion.
  Context {W O E : Type}.
  Variable p : list_conversion W O E.
  Variable base : sequence_ops W O E.

  Definition model : sequence_ops W O E := {|
    has_slot := has_slot base;
    features := features base;
    apply_sequence := apply_sequence base;
    exact := exact base;
    acquire := first_iter p;
    type_error := is_type_error p;
    replace_error := replace_error base;
    to_list_and_release := build p
  |}.

  Definition slow x msg := convert p (explain base msg) BorrowInput x.
  Lemma selected x msg w out after :
    fast_input base w x = false ->
    fast model x msg w out after <->
    slow x msg w out after /\
      match out with Returned y => exact base ListPayload after y = true | Raised _ => True end.
  Proof.
    intros Hother. change (fast_input model w x = false) in Hother.
    rewrite /fast Hother. exact (split_slow model x msg w out after).
  Qed.

  Lemma slow_at x msg w out after :
    fast_input base w x = false -> effect_at (slow x msg) w out after ->
    (forall y, out = Returned y -> exact base ListPayload after y = true) ->
    effect_at (fast model x msg) w out after.
  Proof.
    intros Hother Hslow Hshape r next. rewrite (selected _ _ _ _ _ Hother) Hslow.
    split; first by intros [H _]. intros [-> ->]. split; first done.
    destruct out; [by apply Hshape|done].
  Qed.

  Lemma exact_at x msg w :
    fast_input base w x = true -> effect_at (fast model x msg) w (Returned x) w.
  Proof.
    intros Hexact out after. change (fast_input model w x = true) in Hexact.
    by rewrite /fast Hexact.
  Qed.
End Conversion.
