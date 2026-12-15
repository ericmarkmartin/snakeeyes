From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Length LengthHint Indexed Collections WithIterator OnError.
From SnakeEyes.Runtime Require Import SequenceIterator EffectProgram HintProgram.

(* Executable specializations use the same snapshot timing and cleanup
   order as the relational protocol. *)
Section Run.
  Context {W O M N A E : Type}.
  Variable open_it : O -> program W O E.
  Variable capture : W -> O -> M.
  Variable hint : O -> program W N E.
  Variable serve : O -> M -> N -> program W A E.
  Variable release : O -> option E -> W -> W.

  Definition run_stream src :=
    bind (open_it src) (λ it w, cleanup_with release it
      (bind (hint src) (serve it (capture w it))) w).

  Lemma stream_ok get estimate worker src :
    implements (get src) (open_it src) -> implements (estimate src) (hint src) ->
    (forall it token n, implements (worker it token n) (serve it token n)) ->
    implements (using_iterator get capture estimate worker (released release) src)
      (run_stream src).
  Proof.
    intros Hopen Hhint Hworker. apply bind_ok; first done.
    intros it w. exact (cleanup_ok release it _ _ (bind_ok _ _ _ _ Hhint
      (Hworker it (capture w it))) w).
  Qed.

  Definition dispose_error x (run : program W A E) : program W A E := λ w,
    match run w with
    | (Raised e,mid) => (Raised e,release x (Some e) mid)
    | response => response
    end.

  Lemma dispose_ok x step run :
    implements step run ->
    implements (on_error (released release) x step) (dispose_error x run).
  Proof.
    intros Hrun w out last. have Hstep := Hrun w. rewrite /dispose_error.
    destruct (run w) as [[v|e] mid]; simpl in Hstep.
    - destruct out as [y|err]; first exact (Hstep _ _).
      split; [intros (first & Hbad & _); apply Hstep in Hbad as [Hbad _]|intros [Hbad _]];
        discriminate.
    - destruct out as [y|err].
      + split; [intros Hbad; apply Hstep in Hbad as [Hbad _]|intros [Hbad _]]; discriminate.
      + split.
        * intros (first & Hfail & Hdrop). apply Hstep in Hfail as [[= ->] ->]. done.
        * intros [[= ->] ->]. exists mid. split; [by apply Hstep|done].
  Qed.
End Run.

Record iterator_program (W O M E : Type) (maximum : Z) := IteratorProgram {
  open_source : O -> program W O E;
  capture_next : W -> O -> M;
  guess : hint_program W O E maximum;
  defaults : array_kind -> length_value maximum;
  reserve : program W O E;
  extend_list : O -> O -> M -> length_value maximum -> program W unit E;
  make_tuple : O -> length_value maximum -> program W O E
}.
Arguments IteratorProgram {W O M E maximum} _ _ _ _ _ _ _.
Arguments open_source {W O M E maximum} _.
Arguments capture_next {W O M E maximum} _.
Arguments guess {W O M E maximum} _.
Arguments defaults {W O M E maximum} _.
Arguments reserve {W O M E maximum} _.
Arguments extend_list {W O M E maximum} _.
Arguments make_tuple {W O M E maximum} _.

Section Implementation.
  Context {W O M E : Type} {maximum : Z}.
  Variable p : iterator_program W O M E maximum.
  Local Notation primary := (open_source p).
  Local Notation slot := (capture_next p).
  Local Notation estimator k := (HintProgram.run (guess p) (defaults p k)).
  Local Notation release := (drop (guess p)).

  Definition model : sequence_iterator W O M E maximum :=
    SequenceIterator (λ src, related (primary src)) slot
      (HintProgram.model (guess p)) (defaults p) (related (reserve p))
      (λ dst it token n, related (extend_list p dst it token n))
      (λ it n, related (make_tuple p it n)).

  Definition fill_list dst := run_stream primary slot (estimator ListPayload)
    (extend_list p dst) release.
  Definition run_list src := bind (reserve p)
    (λ dst, dispose_error release dst (bind (fill_list dst src) (λ _, ret dst))).
  Definition run_tuple := run_stream primary dynamic (estimator TuplePayload)
    (λ it (_ : unit), make_tuple p it) release.
  Definition run kind := match kind with ListPayload => run_list | TuplePayload => run_tuple end.

  Lemma fill_ok dst src : implements (fill model dst src) (fill_list dst src).
  Proof. apply stream_ok; [apply related_ok|apply HintProgram.run_ok|intros; apply related_ok]. Qed.

  Lemma list_ok src : implements (as_list model src) (run_list src).
  Proof.
    apply bind_ok; first apply related_ok. intros dst.
    apply dispose_ok, bind_ok; [apply fill_ok|intros; apply ret_ok].
  Qed.

  Lemma tuple_ok src : implements (as_tuple model src) (run_tuple src).
  Proof. apply stream_ok; [apply related_ok|apply HintProgram.run_ok|intros; apply related_ok]. Qed.

  Lemma run_ok kind src : implements (collect_iterator model kind src) (run kind src).
  Proof. destruct kind; [apply list_ok|apply tuple_ok]. Qed.
End Implementation.
