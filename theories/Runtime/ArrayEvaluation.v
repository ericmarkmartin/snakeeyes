From Stdlib Require Import PeanoNat Lia ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  ArrayDrain ArrayProgram.
Local Open Scope nat_scope.

(* Remove the option only when a well-founded bound proves execution
   cannot exhaust its budget. In particular, there is no manufactured
   exception for exhausting fuel. *)
Definition obtain {A : Type} (o : option A) (present : o <> None) : A :=
  match o as r return (r <> None -> A) with
  | Some x => fun _ => x
  | None => fun absurd => False_rect _ (absurd eq_refl)
  end present.

Lemma obtained {A : Type} (o : option A) present :
  o = Some (obtain o present).
Proof. by destruct o. Qed.

Section Evaluation.
  Context {W O M N C A E : Type}.
  Variable p : array_program W O M N C A E.
  Variable it : O.
  Variable token : M.
  Variable rank : C -> W -> nat.
  Local Notation m := (ArrayProgram.model p).
  Local Notation next := (advance p it token).
  Local Notation loop := (simulate p it token).
  Local Notation start := (ArrayProgram.execute p it token).

  Definition decreases := forall c w d after,
    step m it token c w (Returned (inl d)) after -> rank d after < rank c w.
  Hypothesis Hstep : decreases.

  Lemma enough fuel c w :
    rank c w < fuel -> loop fuel c w <> None.
  Proof.
    revert c w. induction fuel as [|fuel IH]; intros c w Hbound; first lia.
    rewrite /=. destruct (next w) as [[[x|]|e] mid] eqn:Hread; try discriminate.
    destruct (transfer p c x mid) as [[d|e] after] eqn:Hstore; last discriminate.
    have Hmove : step m it token c w (Returned (inl d)) after.
    { apply accepted. exists x,mid. rewrite /m /ArrayProgram.model /read /store /related /=.
      by rewrite Hread Hstore. }
    apply IH. have Hsmaller := Hstep c w d after Hmove. lia.
  Qed.

  (* Count only calls to advance, using the rank after allocating
     the initial cursor. An allocation failure needs no such calls. *)
  Definition budget n w :=
    match allocate p n w with
    | (Raised _,_) => 0
    | (Returned c,mid) => S (rank c mid)
    end.

  Lemma has_result n w : start (budget n w) n w <> None.
  Proof.
    rewrite /ArrayProgram.execute /budget.
    destruct (allocate p n w) as [[c|e] mid]; last discriminate.
    apply enough. lia.
  Qed.

  Definition run n : program W A E := fun w => obtain _ (has_result n w).

  Lemma run_ok n :
    implements (build m it token n) (run n).
  Proof.
    intros w. apply (execute_ok p it token (budget n w) n w).
    rewrite -surjective_pairing. exact (obtained _ (has_result n w)).
  Qed.

  Lemma agrees fuel n w answer :
    start fuel n w = Some answer -> answer = run n w.
  Proof.
    destruct answer as [out after]. intros Hrun.
    have Htrace := proj2 (execute_ok p it token fuel n w _ _ Hrun out after) ltac:(done).
    apply (run_ok n w) in Htrace as [-> ->]. by rewrite -surjective_pairing.
  Qed.
End Evaluation.
