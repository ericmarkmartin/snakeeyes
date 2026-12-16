From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Lockstep SequentialEmbedding.

(* The first result can end the program or supply input to a second
   sequential machine. Both share the entire current state. Retain
   the first value in the waiting frame until the second returns. *)
Inductive follow_control (T U A C : Type) :=
  | InFirst (term : T)
  | InSecond (saved : A) (term : U)
  | FollowDone (out : C).
Arguments InFirst {T U A C} _.
Arguments InSecond {T U A C} _ _.
Arguments FollowDone {T U A C} _.

Section Control.
  Context {T U A B C S : Type}.
  Variable first : sequential T A S.
  Variable second : sequential U B S.
  Variable choose : A -> C + U.
  Variable combine : A -> B -> C.
  Local Notation term := (follow_control T U A C).

  Definition use_second (saved : A) (q : U) : term :=
    match result_of second q with
    | Some b => FollowDone (combine saved b)
    | None => InSecond saved q
    end.
  Definition next_from (v : A) : term :=
    match choose v with
    | inl out => FollowDone out
    | inr q => use_second v q
    end.
  Definition use_first (p : T) : term :=
    match result_of first p with
    | Some v => next_from v
    | None => InFirst p
    end.
  Definition follow_result (q : term) :=
    match q with FollowDone out => Some out | _ => None end.

  Inductive follow_step : term -> S -> term -> S -> Prop :=
    | FollowFirst p σ q τ :
        advance first p σ q τ -> follow_step (InFirst p) σ (use_first q) τ
    | FollowSecond v p σ q τ :
        advance second p σ q τ -> follow_step (InSecond v p) σ (use_second v q) τ.

  Lemma follow_laws : LanguageMixin FollowDone follow_result (quiet follow_step).
  Proof.
    constructor; first done.
    - intros [p|a q|out] v Hv; try done. by injection Hv as ->.
    - intros p σ κ q τ forks (_ & _ & Hmove). by destruct Hmove.
  Qed.

  Definition follow_sequence := Sequential FollowDone follow_result follow_step follow_laws.

  Lemma first_done v : use_first (result_term first v) = next_from v.
  Proof.
    have H : result_of first (result_term first v) = Some v :=
      to_of_val (Λ:=sequential_language first) v.
    by rewrite /use_first H.
  Qed.

  Lemma second_done v b :
    use_second v (result_term second b) = FollowDone (combine v b).
  Proof.
    have H : result_of second (result_term second b) = Some b :=
      to_of_val (Λ:=sequential_language second) b.
    by rewrite /use_second H.
  Qed.

  Lemma first_context : sequential_context first follow_sequence use_first.
  Proof.
    constructor.
    - intros p H. by rewrite /use_first H.
    - intros p σ q τ Hstep. have Hactive : result_of first p = None.
      { eapply (val_stuck (Λ:=sequential_language first) p σ [] q τ []). done. }
      rewrite /use_first Hactive. by apply FollowFirst.
    - intros p σ d τ Hactive Hmove. rewrite /use_first Hactive in Hmove.
      change (follow_step (InFirst p) σ d τ) in Hmove.
      inversion Hmove; subst. by eexists.
  Qed.

  Lemma second_context v : sequential_context second follow_sequence (use_second v).
  Proof.
    constructor.
    - intros p H. by rewrite /use_second H.
    - intros p σ q τ Hstep. have Hactive : result_of second p = None.
      { eapply (val_stuck (Λ:=sequential_language second) p σ [] q τ []). done. }
      rewrite /use_second Hactive. by apply FollowSecond.
    - intros p σ d τ Hactive Hmove. rewrite /use_second Hactive in Hmove.
      change (follow_step (InSecond v p) σ d τ) in Hmove.
      inversion Hmove; subst. by eexists.
  Qed.
End Control.
