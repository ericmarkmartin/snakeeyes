From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram CacheProgram CacheBuilder
  BuilderSuccess NamespaceProgram ExecProgram ScopedCall RegisteredDrop RunLedger
  CompilerStages CompilerLedger CompilerProgram PathProgram ByteLedger ByteProgram ModulePublish.

Section Program.
  Context {S T : Type} `{Countable Id}.
  Variable compiler : CompilerProgram.callbacks S Id T.
  Variable executor : PathProgram.callbacks S Id.
  Local Notation obj := (PathProgram.objects executor).
  Local Notation b := (NamespaceProgram.cache (setup obj)).
  Local Notation drop := (CompilerProgram.release compiler).
  Local Notation W := (world S Id).
  Local Notation output := (CacheLedger.issued_roots Some).

  Definition public : profile S Id Id := {|
    make := CompilerStages.compile (CompilerProgram.public compiler);
    module_ops := ByteProgram.public executor;
    release_code := EffectProgram.released drop
  |}.

  Definition counted : profile W Id Id := {|
    make := CompilerStages.compile (CompilerProgram.counted compiler);
    module_ops := ByteProgram.counted executor;
    release_code := EffectProgram.released (RegisteredDrop.counted Some drop)
  |}.

  Lemma linked a :
    initializes b -> decodes b ->
    Ledger.tracks ∅ output (publish public a) (publish counted a).
  Proof.
    intros Hinit Hdecode. apply track_publish.
    - exact (track_compile _ _ (CompilerProgram.linked compiler) a).
    - intros co. exact (track_execute _ _ (ByteProgram.linked executor Hinit Hdecode)
        (argument (a,co))).
    - exact (consume Some drop).
  Qed.

  Definition run a := run_scoped (CompilerProgram.run compiler a)
    (λ co,ByteProgram.run executor (argument (a,co))) drop.

  Theorem run_ok a :
    initializes b -> keeps_module b -> implements (publish public a) (run a).
  Proof.
    intros Hinit Hkeep. apply scoped_ok; first apply CompilerProgram.run_ok.
    intros co. exact (ByteProgram.run_ok executor _ Hinit Hkeep).
  Qed.

  Theorem exact_counted a s rs out t :
    initializes b -> keeps_module b -> decodes b -> run a s = (out,t) ->
    ∀ r after,publish counted a (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof.
    intros Hinit Hkeep Hdecode.
    exact (exact_run None Some _ _ _ (linked a Hinit Hdecode)
      (run_ok a Hinit Hkeep) s rs out t).
  Qed.

  Lemma compile_error a s e t :
    CompilerProgram.run compiler a s = (Raised e,t) -> run a s = (Raised e,t).
  Proof. intros Hfail. by rewrite /run /run_scoped /EffectProgram.bind Hfail. Qed.

  Lemma compiled a s co u out t :
    CompilerProgram.run compiler a s = (Returned co,u) ->
    ByteProgram.run executor (argument (a,co)) u = (out,t) ->
    run a s = (out,drop co (pending out) t).
  Proof.
    intros Hc He. by rewrite /run /run_scoped /EffectProgram.bind Hc /cleanup_with He.
  Qed.
End Program.
