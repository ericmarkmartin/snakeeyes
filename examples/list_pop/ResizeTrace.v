From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage Result Slices.
From SnakeEyes.CPython Require Import ReservePool.
From SnakeEyes.Palladium Require Import ListPop PopPosition PopPositionCases UpdateTrace.
From SnakeEyes.Examples.ListPop Require Import Method Operation ReserveModel.

Section Resize.
  Context `{Countable Id}.
  Variable interp : loc.
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation model := (reserve_slices interp effects base).
  Local Notation release := (λ z (_ : option loc), on_item_release effects z).
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (Z.of_nat (length pre)).
  Local Notation remaining := (pre ++ post)%list.
  Local Notation changed := (changed_world x header pre post w).
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload items).
  Hypothesis Hprotected : ∀ before after, on_item_release effects y before after -> after = before.

  Lemma position_contents : contents (arrays model) ListPayload w x = Some items.
  Proof. by rewrite /reserve_slices /storage_arrays /= /storage_contents Hrow /= initialized_full. Qed.

  Lemma read_position_hit r after :
    read_at model x i w r after -> r = Returned y ∧ after = w.
  Proof.
    intros (xs & Hitems & Hread). rewrite position_contents in Hitems. injection Hitems as <-.
    have Hhit := position_index pre y post. inversion Hread; split; congruence.
  Qed.

  (* A rollback restores the suffix before the client releases its
     temporary. A commit removes exactly this occurrence of y. *)
  Lemma splice_position_cases out final :
    list_splice model x i (i+1)%Z None w out final ->
    (out = Returned tt ∧ final = changed) ∨
    (∃ pool, out = Raised (selected_error interp pool) ∧ final = w).
  Proof.
    inversion 1 as [e after Hprepare|ys mid e after Hprepare Herror|
      ys mid xs installed after Hprepare Hitems Hcommit Hcleanup]; subst.
    - by destruct Hprepare.
    - destruct Hprepare as [[= ->] Hmid]. subst mid. destruct Herror as [[pool ->] ->]. right. by exists pool.
    - destruct Hprepare as [[= ->] Hmid]. subst mid. rewrite position_contents in Hitems. injection Hitems as <-.
      destruct (position_splice pre y post) as [Hcut Hshort].
      rewrite Hcut in Hcleanup. rewrite Hshort in Hcommit.
      destruct Hcommit as [(hd & previous & Hprev & _ & ->) _].
      rewrite Hrow in Hprev. injection Hprev as <- <-. left. split; first done.
      by apply Hprotected.
  Qed.

  Lemma remove_position_cases out final :
    remove_at model release x i y w out final ->
    (out = Returned tt ∧ final = changed) ∨
    (∃ pool, out = Raised (selected_error interp pool) ∧ final = w).
  Proof.
    intros (mid & Hdelete & Hrelease).
    destruct (splice_position_cases _ _ Hdelete) as [[-> ->]|(pool & -> & ->)].
    - by left.
    - right. exists pool. split; first done. by apply Hprotected.
  Qed.

  Variable n : Z.
  Hypothesis Hindex : pop_index (length items) n = i.
  Local Notation update := (λ _ : Id, delete_selected model release n x).

  Theorem position_trace count out final :
    update_trace (read_selected model n x) update w count out final ->
    (count = 4%nat ∧ out = Returned y ∧ final = changed) ∨
    (∃ pool, count = 2%nat ∧ out = Raised (selected_error interp pool) ∧ final = w).
  Proof.
    intros Hrun.
    apply (selected_trace model release x n w items position_contents) in Hrun.
    rewrite Hindex in Hrun.
    inversion Hrun as [e after Hget | z mid e after Hget Hremove |
      z mid after Hget Hremove]; subst.
    - by destruct (read_position_hit _ _ Hget).
    - destruct (read_position_hit _ _ Hget) as [[= ->] ->].
      destruct (remove_position_cases _ _ Hremove) as [[Hbad _]|(pool & [= ->] & ->)]; first done.
      right. by exists pool.
    - destruct (read_position_hit _ _ Hget) as [[= ->] ->].
      destruct (remove_position_cases _ _ Hremove) as [[_ ->]|(pool & Hbad & _)]; last done.
      by left.
  Qed.
End Resize.
