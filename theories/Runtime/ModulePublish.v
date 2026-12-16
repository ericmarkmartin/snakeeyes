From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement FrameScopes Evaluation
  Compilation CompilerStages ImportExecution ByteExecution ScopedCall ExtendLaw Ledger CacheLedger.

(* The filename is reused as the module name. The compiler interprets
   it through the filesystem codec. Import subsequently uses UTF-8 in
   the state left by compilation. *)
Record profile (W O E : Type) := {
  make : CompilerStages.inputs -> effect W O E;
  module_ops : ByteExecution.profile W O E;
  release_code : O -> option E -> W -> W -> Prop
}.
Arguments make {W O E} _.
Arguments module_ops {W O E} _.
Arguments release_code {W O E} _.

Definition argument {O} (a : CompilerStages.inputs * O) : request O :=
  (a.1.2,a.2,None,None).

Section Publish.
  Context {W O E : Type}.
  Variable p : profile W O E.

  Definition call a co := ByteExecution.execute (module_ops p) (argument (a,co)).
  Definition publish a := scoped (make p a) (call a) (release_code p).
  Definition ready (valid : W -> O -> Prop) :=
    ∀ a s co t,make p a s (Returned co) t -> valid t co.

  Lemma failure a s e t :
    publish a s (Raised e) t ↔ make p a s (Raised e) t ∨
    ∃ co u v,make p a s (Returned co) u ∧ call a co u (Raised e) v ∧
      release_code p co (Some e) v t.
  Proof.
    rewrite /publish /scoped chain_raised. split.
    - intros [H| (co & u & Hc & v & Hrun & Hd)]; [by left|right;by exists co,u,v].
    - intros [H| (co & u & v & Hc & Hrun & Hd)]; first by left.
      right. exists co,u. split; first done. by exists v.
  Qed.
End Publish.

Section Projection.
  Context {W A O P E T : Type}.
  Variable m : execution_model W A O P E.
  Variable cm : compiler W A O E T.

  Definition project : profile W O E := {|
    make := λ a,Compilation.compile cm a.1 a.2 (Some ModuleInput);
    module_ops := ByteExecution.project m;
    release_code := release (frames (evaluator_model cm))
  |}.

  Lemma project_ready : evaluator_model cm = engine m -> ready project (suitable m).
  Proof. intros Hengine a s co t Hc. exact (compiled_ready m cm _ _ s co t Hengine Hc). Qed.

  Theorem publish_exact source name s out t :
    publish project (source,name) s out t ↔ ImportExecution.publish m cm source name s out t.
  Proof.
    apply chain_iff; first done. intros co u r v. unfold cleanup.
    f_equiv. intros w. apply and_iff_compat_r. apply execute_exact.
  Qed.
End Projection.

Section Refinement.
  Context {W O E : Type}.
  Variable p q : profile W O E.
  Record compatible := {
    compiler_ok : ∀ a,refines (make p a) (make q a);
    executor_ok : ByteExecution.compatible (module_ops p) (module_ops q);
    release_ok : subrelease (release_code p) (release_code q)
  }.

  Lemma refine a : compatible -> refines (publish p a) (publish q a).
  Proof.
    intros H. apply refines_chain; first apply (compiler_ok H).
    intros co. apply refines_cleanup; first apply (release_ok H).
    apply ByteExecution.refine,(executor_ok H).
  Qed.
End Refinement.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Variable p : profile S Id Id.
  Variable q : profile (S * gmultiset Id) Id Id.
  Local Notation give := (issued_roots Some).

  Lemma track_publish a :
    tracks ∅ give (make p a) (make q a) ->
    (∀ co,tracks ∅ give (call p a co) (call q a co)) ->
    consumes (λ x,{[+ x +]}) (release_code p) (release_code q) ->
    tracks ∅ give (publish p a) (publish q a).
  Proof. intros Hc He Hd. exact (track_scoped_call _ _ _ _ _ _ _ Hd Hc He). Qed.
End Accounting.
