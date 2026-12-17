From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement FrameScopes Evaluation
  Compilation CompilerStages ScopedCall ScopedOutcome Ledger CacheLedger.

(* The two fixed call sites select Py_eval_input and a null locals
   argument. The evaluator receives the globals after all compiler
   callbacks and the release of the decoded filename. *)
Record profile (W O E : Type) := {
  make : CompilerStages.inputs -> effect W O E;
  evaluate : O * O -> effect W O E;
  release_code : O -> option E -> W -> W -> Prop
}.
Arguments make {W O E} _.
Arguments evaluate {W O E} _.
Arguments release_code {W O E} _.

Section Expression.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Definition ready (valid : W -> O * O -> Prop) a g w :=
    ∀ co t,make p a w (Returned co) t -> valid t (co,g).

  Definition execute a g := scoped (make p a) (λ co,evaluate p (co,g)) (release_code p).

  Lemma failure a g w e t :
    execute a g w (Raised e) t ↔ make p a w (Raised e) t ∨
    ∃ co u v,make p a w (Returned co) u ∧ evaluate p (co,g) u (Raised e) v ∧
      release_code p co (Some e) v t.
  Proof. exact (ScopedOutcome.failure (make p a) (λ co,evaluate p (co,g)) (release_code p) w e t). Qed.

  Lemma success a g w x t :
    execute a g w (Returned x) t ↔
    ∃ co u v,make p a w (Returned co) u ∧ evaluate p (co,g) u (Returned x) v ∧
      release_code p co None v t.
  Proof. exact (ScopedOutcome.success (make p a) (λ co,evaluate p (co,g)) (release_code p) w x t). Qed.
End Expression.

Definition defaults {O} (x : O * O) := Env x.1 x.2 None.
Definition valid_defaults {W A O E} (m : evaluator W A O E) w x :=
  valid m w (defaults x) empty.

Section Projection.
  Context {W A O E T : Type}.
  Variable m : compiler W A O E T.
  Local Notation ev := (evaluator_model m).

  Definition project : profile W O E := {|
    make := λ a,Compilation.compile m a.1 a.2 (Some Expression);
    evaluate := λ pair,eval_code ev (defaults pair);
    release_code := release (frames ev)
  |}.

  Lemma ready_exact source filename g w :
    ready project (valid_defaults ev) (source,filename) g w ↔
    globals_ready m source filename g w.
  Proof.
    split.
    - intros H co t Hc. destruct (H co t Hc) as [Hd [Hm _]]. done.
    - intros H co t Hc. exact (ready_to_evaluate m _ _ _ _ _ _ H Hc).
  Qed.

  Lemma execute_exact source filename g :
    execute project (source,filename) g = Compilation.execute m source filename g.
  Proof. reflexivity. Qed.
End Projection.

Section Refinement.
  Context {W O E : Type}.
  Variable p q : profile W O E.

  Record compatible := {
    make_ok : ∀ a,refines (make p a) (make q a);
    evaluate_ok : ∀ x,refines (evaluate p x) (evaluate q x);
    release_ok : subrelease (release_code p) (release_code q)
  }.

  Lemma refine a g : compatible -> refines (execute p a g) (execute q a g).
  Proof.
    intros H. apply refines_chain; first apply (make_ok H).
    intros co. apply refines_cleanup; [apply (release_ok H)|apply (evaluate_ok H)].
  Qed.
End Refinement.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Variable p : profile S Id Id.
  Variable q : profile (S * gmultiset Id) Id Id.
  Local Notation give := (issued_roots Some).

  Lemma track_execution a g :
    tracks ∅ give (make p a) (make q a) ->
    (∀ co,tracks ∅ give (evaluate p (co,g)) (evaluate q (co,g))) ->
    consumes (λ x,{[+ x +]}) (release_code p) (release_code q) ->
    tracks ∅ give (execute p a g) (execute q a g).
  Proof. intros Hc He Hd. exact (track_scoped_call _ _ _ _ _ _ _ Hd Hc He). Qed.
End Accounting.
