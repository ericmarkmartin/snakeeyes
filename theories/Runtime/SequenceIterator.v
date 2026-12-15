From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Length LengthHint Indexed Collections WithIterator OnError.

Record sequence_iterator (W O M E : Type) (maximum : Z) := SequenceIterator {
  get_stream : O -> effect W O E;
  next_slot : W -> O -> M;
  hints : hint_protocol W O E maximum;
  initial_size : array_kind -> length_value maximum;
  new_list : effect W O E;
  extend : O -> O -> M -> length_value maximum -> effect W unit E;
  build_tuple : O -> length_value maximum -> effect W O E
}.
Arguments SequenceIterator {W O M E maximum} _ _ _ _ _ _ _.
Arguments get_stream {W O M E maximum} _.
Arguments next_slot {W O M E maximum} _.
Arguments hints {W O M E maximum} _.
Arguments initial_size {W O M E maximum} _.
Arguments new_list {W O M E maximum} _.
Arguments extend {W O M E maximum} _.
Arguments build_tuple {W O M E maximum} _.

Section Sequence.
  Context {W O M E : Type} {maximum : Z}.
  Variable m : sequence_iterator W O M E maximum.
  Local Notation get := (get_stream m).
  Local Notation hints_for k := (estimate (hints m) (initial_size m k)).
  Local Notation release := (release_hint (hints m)).

  (* The list owns a fresh destination before invoking __iter__. Its
     loop uses the next slot captured before estimating. Failure releases
     the iterator first and the partially filled destination second. *)
  Definition fill dst := using_iterator get (next_slot m) (hints_for ListPayload)
    (extend m dst) release.
  Definition populate src dst :=
    on_error release dst (chain (fill dst src) (λ _, succeed dst)).
  Definition as_list src := chain (new_list m) (populate src).

  (* Tuple iteration reads its next slot on each advance. The tuple
     builder owns all partial tuples and must dispose of them on error
     before returning to the caller that holds the iterator. *)
  Definition dynamic (_ : W) (_ : O) := tt.
  Definition tuple_worker it (_ : unit) := build_tuple m it.
  Definition as_tuple := using_iterator get dynamic (hints_for TuplePayload)
    tuple_worker release.
  Definition collect_iterator kind :=
    match kind with ListPayload => as_list | TuplePayload => as_tuple end.

  Definition allocated dst (_ : O) w :=
    exists before, new_list m before (Returned dst) w.
  Definition may_extend dst := ready get (next_slot m) (hints_for ListPayload) (allocated dst).
  Definition may_build := ready get dynamic (hints_for TuplePayload) (λ _ _, True).

  Lemma list_success src w dst mid after :
    effect_at (new_list m) w (Returned dst) mid ->
    effect_at (fill dst src) mid (Returned tt) after ->
    effect_at (as_list src) w (Returned dst) after.
  Proof.
    intros Hnew Hfill. apply (chain_success_at _ _ dst w mid); first done.
    have Hstep := chain_success_at _ (λ _ : unit, @succeed W _ E dst)
      tt mid after (Returned dst) after Hfill ltac:(by intros).
    intros [x|e] next; first exact (Hstep _ _).
    split; [intros (first & Hbad & _); apply Hstep in Hbad as [Hbad _]|intros [Hbad _]];
      discriminate.
  Qed.

  Lemma list_failure src w dst mid e done after :
    effect_at (new_list m) w (Returned dst) mid ->
    effect_at (fill dst src) mid (Raised e) done ->
    (forall last, release dst (Some e) done last <-> last = after) ->
    effect_at (as_list src) w (Raised e) after.
  Proof.
    intros Hnew Hfill Hrelease. apply (chain_success_at _ _ dst w mid); first done.
    have Hstep := chain_error_at _ (λ _ : unit, @succeed W _ E dst) _ _ _ Hfill.
    intros [x|exc] next.
    - split; [intros Hbad; apply Hstep in Hbad as [Hbad _]|intros [Hbad _]]; discriminate.
    - exact (cleanup_at _ release dst _ _ done after Hstep Hrelease (Raised exc) next).
  Qed.
End Sequence.

Definition sequence_op kind :=
  match kind with ListPayload => SequenceList | TuplePayload => SequenceTuple end.

(* A profile selects the iterable branch for list inputs. In the tuple
   case, the existing exact tuple/list tests already select that branch. *)
Section Override.
  Context {W O M E : Type} {maximum : Z}.
  Variable m : sequence_iterator W O M E maximum.
  Variable base : collection_model W O E.
  Variable use_iterator : W -> O -> bool.

  Definition routed kind w src : Prop :=
    match kind with
    | ListPayload => use_iterator w src = true
    | TuplePayload => exact_array base TuplePayload w src = false /\
        exact_array base ListPayload w src = false
    end.

  Definition model : collection_model W O E := {|
    arrays := arrays base;
    entries := entries base;
    exact_dict := exact_dict base;
    exact_array := exact_array base;
    materialize path src w seen out after :=
      match path with
      | IterateList => if use_iterator w src
          then seen = w /\ as_list m src w out after
          else materialize base path src w seen out after
      | IterateTuple => seen = w /\ as_tuple m src w out after
      | _ => materialize base path src w seen out after
      end;
    new_dict := new_dict base;
    detach := detach base;
    drop_entries := drop_entries base;
    build_set := build_set base;
    set_elements := set_elements base
  |}.

  Lemma selected kind src w out after :
    routed kind w src ->
    collect_call model (sequence_op kind) src w out after <->
      collect_iterator m kind src w out after /\
      match out with Returned y => exact_array base kind after y = true | Raised _ => True end.
  Proof.
    destruct kind; rewrite /routed /sequence_op /collect_call /select_route /=
      /collect_iterator.
    - intros Huse. rewrite Huse. split; [by intros (seen & [_ Hiter] & Hshape)|].
      intros [Hiter Hshape]. by exists w.
    - intros [Ht Hl]. rewrite Ht Hl. split; [by intros (seen & [_ Hiter] & Hshape)|].
      intros [Hiter Hshape]. by exists w.
  Qed.

  Lemma iterator_at kind src w out after :
    routed kind w src -> effect_at (collect_iterator m kind src) w out after ->
    (forall y, out = Returned y -> exact_array base kind after y = true) ->
    effect_at (collect_call model (sequence_op kind) src) w out after.
  Proof.
    intros Hroute Hstep Hshape r next. rewrite (selected _ _ _ _ _ Hroute) Hstep.
    split; first by intros [H _]. intros [-> ->]. split; first done.
    destruct out; [by apply Hshape|done].
  Qed.
End Override.
