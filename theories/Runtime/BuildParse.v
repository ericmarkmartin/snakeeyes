From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Construction
  SequenceStorage BuilderProfile Packing RepeatCall BuildValue ObjectBuild
  TupleView ParseArgs GraphArguments ArgumentChoice.

(* A reader of one projection can run between two operations on the
   enclosing state. The extra state is kept exactly, even on error. *)
Definition read_only {W V O E} (view : W -> V) (reader : effect V O E) : effect W O E :=
  λ w out after, reader (view w) out (view w) ∧ after = w.

Lemma read_only_at {W V O E} (view : W -> V) (reader : effect V O E) w r :
  effect_at reader (view w) r (view w) -> effect_at (read_only view reader) w r w.
Proof. intros H out after. rewrite /read_only H. naive_solver. Qed.

Section Graph.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : builder_profile Id.
  Variable empty none system typ : Id.
  Variable allow : bool.
  Local Notation heap := sequence_heap.
  Local Notation read := (choose (arguments system typ) allow).
  Local Notation held := (answer system typ allow).
  Local Notation first := (execution policy empty none).
  Local Notation build := (prediction policy empty none).
  Implicit Types (args : list (ownership * Id)) (w : sequence_world Id).

  Definition roundtrip how args :=
    chain (first how args) (λ t, cleanup no_change t (read_only heap (read t))).

  Definition outcome how args w :=
    match (build how args w).1 with
    | Raised e => Raised e
    | Returned t => held t (heap (build how args w).2)
    end.

  Theorem roundtrip_exact how args w :
    effect_at (roundtrip how args) w (outcome how args w) (build how args w).2.
  Proof.
    have Hstep : effect_at (first how args) w (build how args w).1 (build how args w).2 by done.
    unfold outcome. destruct (build how args w) as [[t|e] mid].
    - eapply chain_success_at; first exact Hstep.
      eapply cleanup_at; last done. apply read_only_at, choice_exact.
    - by eapply chain_error_at; exact Hstep.
  Qed.

  Lemma installed items w :
    read_tuple (heap (assembled policy items w)) (fresh_sequence w) = Some items.
  Proof. by rewrite /read_tuple /assembled /put_payload /= lookup_insert_eq /sequence_record /= initialized_full. Qed.

  Lemma automatic mode x w :
    (outcome Automatic [(mode,x)] w, (build Automatic [(mode,x)] w).2) =
      (match read_tuple (heap w) x with
       | None => Raised system
       | Some [] => if allow then Returned x else Raised typ
       | Some [y] => Returned y
       | _ => Raised typ
       end, w).
  Proof.
    change (outcome Automatic [(mode,x)] w) with (held x (heap w)).
    unfold answer, decision.
    by destruct (read_tuple (heap w) x) as [[|y [|z xs]]|], allow.
  Qed.

  Lemma grouped mode x w :
    (outcome ExplicitTuple [(mode,x)] w, (build ExplicitTuple [(mode,x)] w).2) =
      if bool_decide (payload_limit policy TuplePayload < 1)%Z then
        (Raised (build_fault policy AllocationFailed), w)
      else (Returned x, assembled policy [x] w).
  Proof.
    unfold outcome. change (build ExplicitTuple [(mode,x)] w) with (predict policy empty [x] w).
    unfold predict. change (over_budget policy [x]) with
      (bool_decide (payload_limit policy TuplePayload < 1)%Z).
    destruct (bool_decide (payload_limit policy TuplePayload < 1)%Z); first done.
    unfold answer, decision. cbn [fst snd]. by rewrite installed.
  Qed.
End Graph.
