From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Modules ImportCache
  CacheProgram CacheProfile CachePlain CacheLedger CacheBuilder BuilderSuccess
  NamespaceLedger NamespaceProgram ModuleNamespace EvaluationLedger ModuleRunner
  ModuleEvaluation ScopedCall DiscardThen MetadataLedger ModuleMetadata.

(* Namespace setup and execution use exactly the same table, resolver
   and removal policy. The table can change between any two callbacks. *)
Record callbacks (S Id : Type) := {
  setup : NamespaceProgram.callbacks S Id;
  file : S -> Id -> Id;
  bootstrap : EffectProgram.program S Id Id;
  fixup : fields Id * Id -> EffectProgram.program S Id Id;
  eval : Id * Id -> EffectProgram.program S Id Id;
  absent : Id -> S -> Id * S
}.
Arguments setup {S Id} _.
Arguments file {S Id} _.
Arguments bootstrap {S Id} _.
Arguments fixup {S Id} _.
Arguments eval {S Id} _.
Arguments absent {S Id} _.

Section Assembly.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation init := (setup c).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation reg := (CachePlain.plain p (chars b)).
  Local Notation q := (CacheProfile.profile p).
  Local Notation drop := (dispose p).
  Local Notation W := (world S Id).

  Definition engine : ModuleRunner.callbacks S Id := {|
    ModuleRunner.table := p;
    ModuleRunner.spelling := chars b;
    ModuleRunner.cleanup := NamespaceProgram.cleanup init;
    ModuleRunner.eval := eval c;
    ModuleRunner.absent := absent c
  |}.

  Definition public : profile S Id Id := {|
    prepare := namespace (NamespaceProgram.public init);
    filename := file c;
    external := related (bootstrap c);
    ModuleMetadata.fixup := λ a,related (fixup c a);
    evaluate := ModuleEvaluation.execute (ModuleRunner.public engine);
    release := release_value (module_ops reg)
  |}.

  Definition counted : profile W Id Id := {|
    prepare := namespace (NamespaceProgram.counted init);
    filename := λ w,file c w.1;
    external := observe Some (λ _ : unit,bootstrap c) (λ _,None) tt;
    ModuleMetadata.fixup := observe Some (fixup c) (λ _,None);
    evaluate := ModuleEvaluation.execute (ModuleRunner.counted engine);
    release := release_value (module_ops q)
  |}.

  Lemma linked : initializes b -> links public counted.
  Proof.
    intros Hinit. constructor.
    - intros n. exact (track_namespace _ _ (NamespaceProgram.linked init Hinit) n).
    - done.
    - exact (track_answer Some (λ _ : unit,bootstrap c) tt).
    - intros a. exact (track_answer Some (fixup c) a).
    - intros a. exact (EvaluationLedger.track_execute _ _ a (ModuleRunner.linked engine)).
    - apply consume_one.
  Qed.

  Definition metadata (a : request Id * Id) s :=
    run_scoped (bootstrap c) (λ ext,fixup c (select public s a,ext)) drop s.
  Definition body a := run_after (metadata a) drop (ModuleRunner.run engine (frame a)).
  Definition run a := run_scoped (NamespaceProgram.run init (name a)) (λ d,body (a,d)) drop.

  Lemma metadata_ok a : implements (configure public a) (metadata a).
  Proof.
    intros s. exact (scoped_ok _ _ _ (λ ext,fixup c (select public s a,ext)) drop
      (related_ok (bootstrap c)) (λ ext,related_ok (fixup c (select public s a,ext))) s).
  Qed.

  Lemma body_ok a : implements (perform public a) (body a).
  Proof. apply follow_ok; [apply metadata_ok|apply ModuleRunner.run_ok]. Qed.

  Theorem run_ok a :
    initializes b -> keeps_module b -> implements (execute public a) (run a).
  Proof.
    intros Hinit Hkeep. apply scoped_ok.
    - exact (NamespaceProgram.run_ok init Hinit Hkeep (name a)).
    - intros d. apply body_ok.
  Qed.

  Lemma external_failed a s e t :
    bootstrap c s = (Raised e,t) -> body a s = (Raised e,t).
  Proof. intros Hget. by rewrite /body /run_after /metadata /run_scoped /EffectProgram.bind Hget. Qed.

  Lemma fixup_failed a s ext u e t :
    bootstrap c s = (Returned ext,u) ->
    fixup c (select public s a,ext) u = (Raised e,t) ->
    body a s = (Raised e,drop ext (Some e) t).
  Proof.
    intros Hget Hfix.
    by rewrite /body /run_after /metadata /run_scoped /EffectProgram.bind /cleanup_with Hget Hfix.
  Qed.

  Lemma ready a s ext u x t :
    bootstrap c s = (Returned ext,u) ->
    fixup c (select public s a,ext) u = (Returned x,t) ->
    body a s = ModuleRunner.run engine (frame a) (drop x None (drop ext None t)).
  Proof.
    intros Hget Hfix.
    by rewrite /body /run_after /metadata /run_scoped /EffectProgram.bind /cleanup_with Hget Hfix.
  Qed.
End Assembly.
