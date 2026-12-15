From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage Result Slices Effects Length.
From SnakeEyes.CPython Require Import ReservePool.
From SnakeEyes.Palladium Require Import ListPop PopPositionCases UpdateTrace ForeignMeasurement.
From SnakeEyes.Examples.ListPop Require Import Method Operation ReserveModel ResizeTrace.

Section Measure.
  Context `{Countable Id}.
  Variable interp : loc.
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation model := (reserve_slices interp effects base).
  Local Notation release := (λ z (_ : option loc), on_item_release effects z).
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (changed_world x header pre post w).
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload items).
  Hypothesis Hprotected : ∀ before after, on_item_release effects y before after -> after = before.
  Hypothesis Hindex : i = Z.of_nat (length pre).
  Local Notation classify :=
    (position_trace interp effects base x y pre post header w Hrow Hprotected n Hindex).

  Lemma reached_selected z mid :
    pop_effect model release x i w (Returned z) mid -> z = y ∧ mid = changed.
  Proof.
    intros Hpop. apply update_erase in Hpop as (steps & Htrace).
    have Hitems := position_contents interp effects base x y pre post header w Hrow.
    apply (selected_trace model release x n w items Hitems) in Htrace.
    destruct (classify _ _ _ Htrace) as [(_ & [= ->] & ->)|(pool & _ & Hbad & _)]; done.
  Qed.

  Context {Slot : Type}.
  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Variable fn : Slot.
  Local Notation trace := (release_trace (max_int ssize_t) lookup missing invoke
    (delete_selected model release) (read_selected model) release n n x w).

  (* A failed resize is observed before the method is invoked. Once
     committed, the selected method may mutate the world further,
     whether or not its own result is exceptional. *)
  Theorem measure_position count out seen after :
    lookup changed y = Some fn ->
    trace count out seen after ->
    (∃ pool, count = 3%nat ∧ out = Raised (selected_error interp pool) ∧ seen = w ∧ after = w) ∨
    (count = 6%nat ∧ invoke fn y changed out seen ∧ after = seen).
  Proof.
    intros Hknown (steps & r & mid & Htrace & Hnext).
    destruct (classify _ _ _ Htrace) as [(Hs & Hr & Hmid)|(pool & Hs & Hr & Hmid)];
      subst steps r mid.
    - destruct Hnext as [-> [Hmeasure Hrelease]]. right.
      split; first done. split; last by apply Hprotected. exact (known_slot Hknown Hmeasure).
    - left. by exists pool.
  Qed.
End Measure.
