From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement ImportExecution
  CacheProgram CacheBuilder BuilderSuccess ModuleNamespace NamespaceProgram
  ModuleEvaluation ModuleRunner ModuleMetadata MetadataLedger ExecProgram RunLedger.

Section Execution.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation init := (setup c).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation p := (public c).
  Local Notation q := (ExecProgram.counted c).

  Theorem exact_counted a s rs out t :
    initializes b -> keeps_module b -> ExecProgram.run c a s = (out,t) ->
    ∀ r after,ModuleMetadata.execute q a (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof.
    intros Hinit Hkeep.
    exact (exact_run None Some _ _ _ (track_execute p q (linked c Hinit) a)
      (run_ok c a Hinit Hkeep) s rs out t).
  Qed.

  Context {A P : Type}.
  Variable m : execution_model S A Id P Id.
  Local Notation api := (ModuleMetadata.project m).

  (* These are obligations on primitive callbacks. In particular the
     deterministic eval program must realize actual frame evaluation,
     and the cleanup and final lookup must model the same registry. *)
  Record stages := {
    build : ModuleNamespace.compatible (NamespaceProgram.public init)
      (ModuleNamespace.project m);
    body : ModuleEvaluation.compatible (ModuleRunner.public (ExecProgram.engine c))
      (ModuleEvaluation.project m);
    path : ∀ s co,file c s co = filename_of m s co;
    bootstrap : refines (ModuleMetadata.external p) (ImportExecution.external m);
    fixup : ∀ a,refines (ModuleMetadata.fixup p a) (ModuleMetadata.fixup api a)
  }.

  Theorem compatible : stages -> ModuleMetadata.compatible p api.
  Proof.
    intros Hlinks. constructor.
    - intros n s out t Hrun. apply (namespace_exact m n s out t).
      exact (ModuleNamespace.refine _ _ n (build Hlinks) s out t Hrun).
    - exact (path Hlinks).
    - exact (bootstrap Hlinks).
    - exact (fixup Hlinks).
    - intros a. exact (ModuleEvaluation.refine _ _ a (body Hlinks)).
    - exact (ModuleEvaluation.release_ok _ _ (body Hlinks)).
  Qed.

  Corollary correct n co src cp s out t :
    stages -> initializes b -> keeps_module b ->
    ExecProgram.run c (n,co,src,cp) s = (out,t) ->
    exec_object m n co src cp s out t.
  Proof.
    intros Hstage Hinit Hkeep Hrun. rewrite -execute_exact.
    apply (ModuleMetadata.refine _ _ _ (compatible Hstage)).
    by apply (run_ok c _ Hinit Hkeep s); rewrite Hrun.
  Qed.
End Execution.
