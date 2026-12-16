From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Modules Codecs CacheProgram CacheBuilder BuilderSuccess CacheLedger
  NamespaceProgram MetadataLedger ExecProgram PathProgram ProductDrop
  ExtendLoan ScopedCall ByteExecution ByteLedger.

Section Execution.
  Context {S : Type} `{Countable Id}.
  Variable c : PathProgram.callbacks S Id.
  Local Notation obj := (PathProgram.objects c).
  Local Notation b := (NamespaceProgram.cache (setup obj)).
  Local Notation release := (dispose (CacheBuilder.callbacks b)).
  Local Notation W := (world S Id).

  Definition public : profile S Id Id := {|
    decode_name := λ raw,related (translate b raw);
    paths := PathProgram.public c;
    evaluate := ModuleMetadata.execute (ExecProgram.public obj)
  |}.

  (* Reuse the insertion model's UTF-8 decoder. A reported success
     must expose actual characters and satisfy the handler-sensitive
     decoding law in the world in which decoding began. *)
  Definition counted : profile W Id Id := {|
    decode_name := decode_call (codec b) UTF8 None;
    paths := PathProgram.counted c;
    evaluate := ModuleMetadata.execute (ExecProgram.counted obj)
  |}.

  Lemma linked : initializes b -> decodes b -> links public counted.
  Proof.
    intros Hinit Hdecode. constructor.
    - intros raw s rs r t ts. cbn [public counted decode_name].
      rewrite (decode_exact _ _ _ _ _ Hdecode).
      exact (track_answer Some (translate b) raw s rs r t ts).
    - apply PathProgram.linked.
    - exact (MetadataLedger.track_execute _ _ (ExecProgram.linked obj Hinit)).
  Qed.

  Definition retire_pair := drop_pair release (drop_opt release).
  Definition retire_all := drop_pair retire_pair (drop_opt release).
  Definition start (a : request Id) :=
    run_extend pair release (translate b (raw a)) (λ _,direct c (cached a)).
  Definition acquire a :=
    run_extend pack retire_pair (start a) (λ saved,PathProgram.run c (lookup_path (a,saved))).
  Definition run a := run_scoped (acquire a) (λ d,ExecProgram.run obj (args (a,d))) retire_all.

  Lemma pair_exact x e s t : release_partial public x e s t ↔ t = retire_pair x e s.
  Proof. apply pair_ok; first done. by apply optional_ok. Qed.

  Lemma release_exact x e s t : release_inputs public x e s t ↔ t = retire_all x e s.
  Proof. apply pair_ok; first apply pair_exact. by apply optional_ok. Qed.

  Lemma start_ok a : implements (partial public a) (start a).
  Proof. apply extend_ok; [done|apply related_ok|intros;apply direct_ok]. Qed.

  Lemma acquire_ok a : implements (inputs public a) (acquire a).
  Proof. apply extend_ok; [apply pair_exact|apply start_ok|intros;apply PathProgram.run_ok]. Qed.

  Theorem run_ok a :
    initializes b -> keeps_module b -> implements (execute public a) (run a).
  Proof.
    intros Hinit Hkeep. apply bind_ok; first apply acquire_ok. intros d s.
    apply (cleanup_at _ _ _ _ _ _ _ (ExecProgram.run_ok obj (args (a,d)) Hinit Hkeep s)).
    intros t. apply release_exact.
  Qed.

  Lemma failed_name a s e t :
    translate b (raw a) s = (Raised e,t) -> run a s = (Raised e,t).
  Proof.
    intros Hfail. by rewrite /run /run_scoped /acquire /start /run_extend /EffectProgram.bind Hfail.
  Qed.

  Lemma failed_cached a s n u e t :
    translate b (raw a) s = (Returned n,u) ->
    direct c (cached a) u = (Raised e,t) ->
    run a s = (Raised e,release n (Some e) t).
  Proof.
    intros Hn Hc. by rewrite /run /run_scoped /acquire /start /run_extend
      /EffectProgram.bind Hn /GuardProgram.guard Hc.
  Qed.

  Lemma failed_source a s n u cp v e t :
    translate b (raw a) s = (Returned n,u) ->
    direct c (cached a) u = (Returned cp,v) ->
    PathProgram.run c (path a,cp) v = (Raised e,t) ->
    run a s = (Raised e,retire_pair (n,cp) (Some e) t).
  Proof.
    intros Hn Hc Hp. by rewrite /run /run_scoped /acquire /start /run_extend
      /EffectProgram.bind Hn /GuardProgram.guard Hc /ret /lookup_path /= Hp.
  Qed.

  Lemma invoked a s d u out t :
    acquire a s = (Returned d,u) -> ExecProgram.run obj (args (a,d)) u = (out,t) ->
    run a s = (out,retire_all d (pending out) t).
  Proof.
    intros Hd Ho. by rewrite /run /run_scoped /EffectProgram.bind Hd /cleanup_with Ho.
  Qed.
End Execution.
