From Stdlib Require Import ssreflect.
From stdpp Require Import base option.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectRefinement Modules
  ImportCache ImportExecution ScopedCall DiscardThen ModuleEvaluation.

(* Left-associated to match the public four-argument object entry. *)
Definition request (O : Type) := (O * O * option O * option O)%type.
Definition fields (O : Type) := (O * O * O * option O)%type.
Definition name {O} (a : request O) := a.1.1.1.
Definition code {O} (a : request O) := a.1.1.2.
Definition source {O} (a : request O) := a.1.2.
Definition cached {O} (a : request O) := a.2.

Record profile (W O E : Type) := {
  prepare : O -> effect W O E;
  filename : W -> O -> O;
  external : effect W O E;
  fixup : fields O * O -> effect W O E;
  evaluate : parameters O -> effect W O E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments prepare {W O E} _.
Arguments filename {W O E} _.
Arguments external {W O E} _.
Arguments fixup {W O E} _.
Arguments evaluate {W O E} _.
Arguments release {W O E} _.

Definition frame {O} (a : request O * O) : parameters O := (name a.1,(code a.1,a.2)).

Section Assembly.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Local Notation argument := (request O * O)%type.

  (* Select co_filename only when the source argument is omitted.
     Freeze the chosen value before resolving _bootstrap_external. *)
  Definition select (w : W) (a : argument) : fields O :=
    (a.2,name a.1,default (filename p w (code a.1)) (source a.1),cached a.1).
  Definition invoke args := scoped (external p) (λ x,fixup p (args,x)) (release p).
  Definition configure (a : argument) : effect W O E := λ w,invoke (select w a) w.
  Definition perform a := followed (configure a) (release p) (evaluate p (frame a)).
  Definition execute a := scoped (prepare p (name a)) (λ d,perform (a,d)) (release p).

  Lemma configured a s x t :
    configure a s (Returned x) t ↔
      ∃ ext u v,external p s (Returned ext) u ∧
      fixup p (select s a,ext) u (Returned x) v ∧ release p ext None v t.
  Proof.
    unfold configure,invoke,scoped. rewrite chain_returned.
    split.
    - intros (ext & u & Hget & v & Hfix & Hd). by exists ext,u,v.
    - intros (ext & u & v & Hget & Hfix & Hd). exists ext,u. split; first done.
      by exists v.
  Qed.

  (* An exception from either importlib operation bypasses execution.
     The dictionary is retired, with that exception still installed. *)
  Lemma metadata_failed a s d u e v :
    effect_at (prepare p (name a)) s (Returned d) u ->
    effect_at (configure (a,d)) u (Raised e) v ->
    ∀ out t,execute a s out t ↔ out = Raised e ∧ release p d (Some e) v t.
  Proof.
    intros Hready Hbad out t. unfold execute,scoped.
    rewrite (chain_at _ _ _ _ _ Hready).
    pose proof (chain_error_at _ (λ x,chain (DiscardThen.discard (release p) x)
      (λ _,evaluate p (frame (a,d)))) _ _ _ Hbad) as Hfail.
    split.
    - intros (mid & Hstep & Hd). by apply Hfail in Hstep as [-> ->].
    - intros [-> Hd]. exists v. split; [by apply Hfail|done].
  Qed.
End Assembly.

Section Model.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Definition project : profile W O E := {|
    prepare := ImportExecution.module_dict m;
    filename := filename_of m;
    external := ImportExecution.external m;
    fixup := λ a,fix_up m a.2 a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2;
    evaluate := ModuleEvaluation.execute (ModuleEvaluation.project m);
    release := release_value (module_ops (registry m))
  |}.

  Theorem execute_exact n co path cp :
    execute project (n,co,path,cp) = exec_object m n co path cp.
  Proof. by destruct path. Qed.
End Model.

Section Refinement.
  Context {W O E : Type}.
  Variable p q : profile W O E.
  Record compatible := {
    prepare_ok : ∀ n,refines (prepare p n) (prepare q n);
    path_ok : ∀ w co,filename p w co = filename q w co;
    external_ok : refines (external p) (external q);
    fixup_ok : ∀ a,refines (fixup p a) (fixup q a);
    evaluate_ok : ∀ a,refines (evaluate p a) (evaluate q a);
    release_ok : subrelease (release p) (release q)
  }.

  Lemma configure_refines a : compatible -> refines (configure p a) (configure q a).
  Proof.
    intros H w. unfold configure. have -> : select p w a = select q w a.
    { by rewrite /select (path_ok H). }
    apply (refines_chain _ _ _ _ (external_ok H)).
    intros x. apply refines_cleanup; [exact (release_ok H)|apply (fixup_ok H)].
  Qed.

  Theorem refine a : compatible -> refines (execute p a) (execute q a).
  Proof.
    intros H. apply refines_chain; first apply (prepare_ok H).
    intros d. apply refines_cleanup; first exact (release_ok H).
    apply follow_refines; [by apply configure_refines|apply (release_ok H)|apply (evaluate_ok H)].
  Qed.
End Refinement.
