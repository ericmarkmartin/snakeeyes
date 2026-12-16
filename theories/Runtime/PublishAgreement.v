From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects Compilation ImportExecution
  CacheProgram CacheBuilder BuilderSuccess NamespaceProgram ExecProgram
  CompilerStages CompilerLedger CompilerProgram PathProgram ByteAgreement
  ModulePublish PublishProgram.

Section Agreement.
  Context {S A P T : Type} `{Countable Id}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : PathProgram.callbacks S Id.
  Variable m : execution_model S A Id P Id.
  Variable cm : compiler S A Id Id T.
  Local Notation obj := (PathProgram.objects e).
  Local Notation b := (NamespaceProgram.cache (setup obj)).
  Local Notation p := (PublishProgram.public c e).
  Local Notation q := (PublishProgram.counted c e).
  Local Notation target := (ModulePublish.project m cm).
  Local Notation code := (CompilerProgram.public c).
  Local Notation selected := (CompilerStages.project cm ModuleInput).

  Record stages := {
    compiler_ok : CompilerStages.compatible code selected;
    code_fields : fields code (certificate cm);
    bytes_ok : ByteAgreement.stages e m
  }.

  Theorem compatible : stages -> ModulePublish.compatible p target.
  Proof.
    intros Hstage. constructor.
    - intros a. exact (CompilerStages.specialize cm ModuleInput code a
        (compiler_ok Hstage) (code_fields Hstage)).
    - exact (ByteAgreement.compatible e m (bytes_ok Hstage)).
    - exact (CompilerStages.drop_ok _ _ (compiler_ok Hstage)).
  Qed.

  (* Only successful compilation establishes the code argument
     precondition. The release of the filename and the audit effects
     have already happened in the world in which it must hold. *)
  Theorem ready :
    stages -> evaluator_model cm = ImportExecution.engine m ->
    ModulePublish.ready p (suitable m).
  Proof.
    intros Hstage Heq a s co t Hmake.
    apply (project_ready m cm Heq a s co t).
    exact (ModulePublish.compiler_ok _ _ (compatible Hstage) a s _ t Hmake).
  Qed.

  Theorem ready_counted :
    stages -> evaluator_model cm = ImportExecution.engine m ->
    ModulePublish.ready q (λ w co,suitable m w.1 co).
  Proof.
    intros Hstage Heq a [s rs] co [t ts] Hmake.
    pose proof (track_compile _ _ (CompilerProgram.linked c) a s rs (Returned co) t ts) as Hcount.
    rewrite right_id in Hcount. apply Hcount in Hmake as [Hplain _].
    exact (ready Hstage Heq a s co t Hplain).
  Qed.

  Theorem correct source name s out t :
    stages -> initializes b -> keeps_module b ->
    PublishProgram.run c e (source,name) s = (out,t) ->
    ImportExecution.publish m cm source name s out t.
  Proof.
    intros Hstage Hinit Hkeep Hrun. rewrite -publish_exact.
    apply (ModulePublish.refine _ _ _ (compatible Hstage)).
    by apply (run_ok c e _ Hinit Hkeep s); rewrite Hrun.
  Qed.
End Agreement.
