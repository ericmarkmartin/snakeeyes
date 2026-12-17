From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Evaluation
  ScopedCall Ledger CacheLedger EvalStages.

(* The two code entry points share function construction and invocation.
   By this stage the builtins lookup and any argument setup have finished.
   The prepared activation is an interpreter resource. *)
Record request (O : Type) := Request {
  constructor : descriptor O;
  namespace : O;
  vector : vector_args O;
  keys : option O
}.
Arguments Request {O} _ _ _ _.
Arguments constructor {O} _.
Arguments namespace {O} _.
Arguments vector {O} _.
Arguments keys {O} _.

Definition setup (O : Type) := (O * O * vector_args O * option O)%type.
Definition setup_for {O} (r : request O) (fn : O) : setup O :=
  (fn,namespace r,vector r,keys r).

Record profile (W A O E : Type) := {
  build : descriptor O -> effect W O E;
  initialize : setup O -> effect W A E;
  dispatch : A -> effect W O E
}.
Arguments build {W A O E} _.
Arguments initialize {W A O E} _.
Arguments dispatch {W A O E} _.

Section Call.
  Context {W A O E : Type}.
  Variable p : profile W A O E.
  Variable drop : O -> option E -> W -> W -> Prop.

  Definition activate r fn := chain (initialize p (setup_for r fn)) (dispatch p).
  Definition call r := scoped (build p (constructor r)) (activate r) drop.

  Definition ordinary (locate : O -> effect W O E) : EvalStages.profile W A O E :=
    {| EvalStages.locate := locate;
       create := λ env b,build p (descriptor_for env b);
       enter := λ env fn,initialize p (fn,locals env,arguments Evaluation.empty,None);
       resume := dispatch p; EvalStages.drop := drop |}.

  Definition simple (env : environment O) b :=
    Request (descriptor_for env b) (locals env) (arguments Evaluation.empty) None.

  Lemma ordinary_call locate env s out t :
    EvalStages.evaluate (ordinary locate) env s out t ↔
    chain (locate (global_dict env)) (λ b,call (simple env b)) s out t.
  Proof. rewrite /EvalStages.evaluate /scoped /acquire chain_assoc. done. Qed.
End Call.

Section Projection.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.

  Definition project : profile W A O E :=
    {| build := construct m;
       initialize := λ a,prepare m a.1.1.1 a.1.1.2 a.1.2 a.2;
       dispatch := λ a,Evaluation.dispatch m a 0%Z None |}.

  Lemma agrees r :
    call project (FrameScopes.release (frames m)) r =
    invoke m (constructor r) (namespace r) (vector r) (keys r).
  Proof. reflexivity. Qed.

  Lemma ordinary_project :
    ordinary project (FrameScopes.release (frames m)) (resolve m) = EvalStages.project m.
  Proof. reflexivity. Qed.
End Projection.

Section Accounting.
  Context {S A : Type} `{Countable Id}.
  Variable p : profile S A Id Id.
  Variable q : profile (S * gmultiset Id) A Id Id.
  Local Notation give := (issued_roots Some).
  Local Notation no := (issued_roots (λ _,None)).

  Record links := {
    function : ∀ d,tracks ∅ give (build p d) (build q d);
    activation : ∀ a,tracks ∅ no (initialize p a) (initialize q a);
    result : ∀ a,tracks ∅ give (dispatch p a) (dispatch q a)
  }.

  Lemma track_call drop release r :
    links -> consumes (λ x,{[+ x +]}) drop release ->
    tracks ∅ give (call p drop r) (call q release r).
  Proof.
    intros Hlink Hd. apply (track_scoped_call Some); [done|apply (function Hlink)|].
    intros fn. apply (track_chain _ no); [apply (activation Hlink)|apply (result Hlink)|done].
  Qed.
End Accounting.
