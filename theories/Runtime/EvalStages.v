From Stdlib Require Import ZArith ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement FrameScopes Evaluation
  ScopedCall ScopedOutcome Ledger CacheLedger.

(* A resolved builtins handle is borrowed. A new function is owned
   during both activation preparation and dispatch. Activations are
   internal to the interpreter and distinct from Python frame objects. *)
Record profile (W A O E : Type) := {
  locate : O -> effect W O E;
  create : environment O -> O -> effect W O E;
  enter : environment O -> O -> effect W A E;
  resume : A -> effect W O E;
  drop : O -> option E -> W -> W -> Prop
}.
Arguments locate {W A O E} _.
Arguments create {W A O E} _.
Arguments enter {W A O E} _.
Arguments resume {W A O E} _.
Arguments drop {W A O E} _.

Section Stages.
  Context {W A O E : Type}.
  Variable p : profile W A O E.
  Definition acquire env := chain (locate p (global_dict env)) (create p env).
  Definition activate env fn := chain (enter p env fn) (resume p).
  Definition evaluate env := scoped (acquire env) (activate env) (drop p).

  Theorem failure env w e t :
    evaluate env w (Raised e) t ↔
    locate p (global_dict env) w (Raised e) t ∨
    (∃ b u,locate p (global_dict env) w (Returned b) u ∧ create p env b u (Raised e) t) ∨
    ∃ fn u v,acquire env w (Returned fn) u ∧
      (enter p env fn u (Raised e) v ∨
        ∃ a ready,enter p env fn u (Returned a) ready ∧ resume p a ready (Raised e) v) ∧
      drop p fn (Some e) v t.
  Proof.
    rewrite /evaluate ScopedOutcome.failure /acquire chain_raised /activate.
    setoid_rewrite chain_raised. tauto.
  Qed.

  Lemma returned env w x t :
    evaluate env w (Returned x) t ↔
    ∃ fn u v,acquire env w (Returned fn) u ∧ activate env fn u (Returned x) v ∧
      drop p fn None v t.
  Proof. exact (ScopedOutcome.success (acquire env) (activate env) (drop p) w x t). Qed.
End Stages.

Section Projection.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.
  Definition descriptor_for (env : environment O) b :=
    Constructor (compiled env) (global_dict env) b None None None.

  Definition project : profile W A O E := {|
    locate := resolve m;
    create := λ env b,construct m (descriptor_for env b);
    enter := λ env fn,prepare m fn (locals env) (arguments Evaluation.empty) None;
    resume := λ a,dispatch m a 0%Z None;
    drop := release (frames m)
  |}.

  Theorem exact env w out t :
    evaluate project env w out t ↔ eval_code m env w out t.
  Proof. rewrite /evaluate /scoped /acquire chain_assoc. done. Qed.
End Projection.

Section Refinement.
  Context {W A O E : Type}.
  Variable p q : profile W A O E.
  Record compatible := {
    lookup_ok : ∀ g,refines (locate p g) (locate q g);
    construct_ok : ∀ env b,refines (create p env b) (create q env b);
    enter_ok : ∀ env fn,refines (enter p env fn) (enter q env fn);
    dispatch_ok : ∀ a,refines (resume p a) (resume q a);
    release_ok : subrelease (drop p) (drop q)
  }.

  Lemma refine env : compatible -> refines (evaluate p env) (evaluate q env).
  Proof.
    intros H. apply refines_chain.
    - apply refines_chain; [apply (lookup_ok H)|apply (construct_ok H)].
    - intros fn. apply refines_cleanup; first apply (release_ok H).
      apply refines_chain; [apply (enter_ok H)|apply (dispatch_ok H)].
  Qed.
End Refinement.

Section Ledger.
  Context {S A : Type} `{Countable Id}.
  Variable p : profile S A Id Id.
  Variable q : profile (S * gmultiset Id) A Id Id.
  Local Notation give := (issued_roots Some).
  Local Notation none := (issued_roots (λ _,None)).
  Record links := {
    builtins : ∀ g,tracks ∅ none (locate p g) (locate q g);
    function : ∀ env b,tracks ∅ give (create p env b) (create q env b);
    activation : ∀ env fn,tracks ∅ none (enter p env fn) (enter q env fn);
    value : ∀ a,tracks ∅ give (resume p a) (resume q a);
    dispose : consumes (λ x,{[+ x +]}) (drop p) (drop q)
  }.

  Theorem track_evaluate env :
    links -> tracks ∅ give (evaluate p env) (evaluate q env).
  Proof.
    intros Hlink. apply (track_scoped_call Some); first apply (dispose Hlink).
    - apply (track_chain _ none); [apply (builtins Hlink)|apply (function Hlink)|done].
    - intros fn. apply (track_chain _ none); [apply (activation Hlink)|apply (value Hlink)|done].
  Qed.
End Ledger.
