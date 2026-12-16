From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement OnFailure
  Modules Evaluation ImportCache ImportExecution RequiredRead DiscardThen.

(* The arguments are the original name, code and module dictionary.
   Globals and locals share that dictionary and its single live loan. *)
Definition parameters (O : Type) := (O * (O * O))%type.

Record profile (W O E : Type) := {
  evaluate : O * O -> effect W O E;
  remove : O -> E -> W -> E -> W -> Prop;
  read : O -> effect W (option O) E;
  missing : O -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments evaluate {W O E} _.
Arguments remove {W O E} _.
Arguments read {W O E} _.
Arguments missing {W O E} _.
Arguments release {W O E} _.

Section Module.
  Context {W O E : Type}.
  Variable p : profile W O E.

  Definition execute (a : parameters O) :=
    followed (OnFailure.on_failure (evaluate p a.2) (remove p a.1)) (release p)
      (required (read p a.1) (missing p a.1)).

  Lemma successful a s value t :
    execute a s (Returned value) t ↔
    ∃ out u v,evaluate p a.2 s (Returned out) u ∧ release p out None u v ∧
      read p a.1 v (Returned (Some value)) t.
  Proof.
    rewrite /execute /followed chain_returned.
    split.
    - intros (x & u & Hrun & Hnext).
      apply OnFailure.on_failure_returned in Hrun.
      rewrite chain_returned in Hnext. destruct Hnext as ([] & v & Hd & Hread).
      destruct Hd as (y & [_ ->] & Hd). rewrite /required chain_returned in Hread.
      destruct Hread as ([o|] & w & Hr & Hout).
      + destruct Hout as [[= <-] ->]. by exists x,u,v.
      + by destruct Hout as (e & [=] & _).
    - intros (x & u & v & Hrun & Hd & Hread).
      exists x,u. split; first by apply OnFailure.on_failure_returned. apply chain_returned.
      exists tt,v. split; first by exists u.
      apply chain_returned. by exists (Some value),t.
  Qed.

  Lemma failed a s old u :
    (∀ out t,evaluate p a.2 s out t ↔ out = Raised old ∧ t = u) ->
    ∀ e t,execute a s (Raised e) t ↔ remove p a.1 old u e t.
  Proof.
    intros Hrun e t. rewrite /execute /followed chain_raised on_failure_raised.
    split.
    - intros [(initial & v & Hbad & Hremove)|(x & v & Hgood & _)].
      + by apply Hrun in Hbad as [[= ->] ->].
      + apply OnFailure.on_failure_returned in Hgood. by apply Hrun in Hgood as [[=] _].
    - intros H. left. exists old,u. split; [by apply Hrun|done].
  Qed.
End Module.

Section Model.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Local Notation reg := (registry m).

  Definition project : profile W O E := {|
    evaluate := λ a,eval_code (engine m) (Env a.1 a.2 None);
    remove := ImportExecution.remove m;
    read := find reg;
    missing := missing_module m;
    release := release_value (module_ops reg)
  |}.

  Theorem execute_exact name code dict :
    execute project (name,(code,dict)) = run_module m name code dict.
  Proof. reflexivity. Qed.
End Model.

Section Refinement.
  Context {W O E : Type}.
  Variable p q : profile W O E.

  Record compatible := {
    eval_ok : ∀ a,refines (evaluate p a) (evaluate q a);
    remove_ok : ∀ name old s e t,remove p name old s e t -> remove q name old s e t;
    lookup_ok : ∀ name,refines (read p name) (read q name);
    miss_ok : ∀ name s e t,missing p name s e t -> missing q name s e t;
    release_ok : subrelease (release p) (release q)
  }.

  Theorem refine a : compatible -> refines (execute p a) (execute q a).
  Proof.
    intros H. apply follow_refines.
    - apply refines_failure; [apply (eval_ok H)|apply (remove_ok H)].
    - exact (release_ok H).
    - apply required_refines; [apply (lookup_ok H)|apply (miss_ok H)].
  Qed.
End Refinement.
