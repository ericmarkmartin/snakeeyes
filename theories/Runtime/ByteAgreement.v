From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement ImportExecution
  CacheProgram CacheBuilder BuilderSuccess NamespaceProgram ModuleMetadata ExecProgram
  ExecAgreement PathDecode PathProgram ByteExecution ByteLedger ByteProgram RunLedger.

Section Execution.
  Context {S : Type} `{Countable Id}.
  Variable c : PathProgram.callbacks S Id.
  Local Notation obj := (PathProgram.objects c).
  Local Notation b := (NamespaceProgram.cache (setup obj)).
  Local Notation p := (ByteProgram.public c).
  Local Notation q := (ByteProgram.counted c).

  Theorem exact_counted a s rs out t :
    initializes b -> keeps_module b -> decodes b -> ByteProgram.run c a s = (out,t) ->
    ∀ r after,ByteExecution.execute q a (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof.
    intros Hinit Hkeep Hdecode.
    exact (exact_run None Some _ _ _ (track_execute p q (linked c Hinit Hdecode) a)
      (run_ok c a Hinit Hkeep) s rs out t).
  Qed.

  Context {A P : Type}.
  Variable m : execution_model S A Id P Id.
  Local Notation api := (ByteExecution.project m).
  Local Notation target := (PathDecode.project m).
  Local Notation path := (PathProgram.public c).

  (* Only the four extra callback obligations introduced by the byte
     entry. The resolver and destructor agree with the object entry's
     by construction. No assumption equates the two string codecs. *)
  Record stages := {
    objects_agree : ExecAgreement.stages obj m;
    utf8 : ∀ raw,refines (decode_name p raw) (decode_name api raw);
    files : ∀ raw,refines (filesystem path raw) (filesystem target raw);
    inference : ∀ a,refines (infer path a) (infer target a);
    reset : ∀ e s t,clear path e s t -> clear target e s t
  }.

  Theorem compatible : stages -> ByteExecution.compatible p api.
  Proof.
    intros Hstage. have Ho := ExecAgreement.compatible obj m (objects_agree Hstage).
    constructor; first apply (utf8 Hstage).
    - constructor.
      + apply (files Hstage).
      + exact (ModuleMetadata.external_ok _ _ Ho).
      + apply (inference Hstage).
      + apply (reset Hstage).
      + exact (ModuleMetadata.release_ok _ _ Ho).
    - intros a. exact (ModuleMetadata.refine _ _ a Ho).
  Qed.

  Corollary correct raw co src cp s out t :
    stages -> initializes b -> keeps_module b ->
    ByteProgram.run c (raw,co,src,cp) s = (out,t) ->
    exec_bytes m raw co src cp s out t.
  Proof.
    intros Hstage Hinit Hkeep Hrun. rewrite -execute_exact.
    apply (ByteExecution.refine _ _ _ (compatible Hstage)).
    by apply (run_ok c _ Hinit Hkeep s); rewrite Hrun.
  Qed.
End Execution.
