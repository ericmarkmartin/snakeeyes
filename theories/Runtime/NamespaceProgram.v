From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Modules
  ImportCache OnFailure CacheProgram CacheProfile CachePlain CacheLedger CacheBuilder
  CacheBuilderRun BuilderSuccess AccountedLedger RemovalProgram NamespaceLedger
  ModuleNamespace.

Record callbacks (S Id : Type) := {
  cache : CacheBuilder.builder S Id;
  cleanup : RemovalProgram.callbacks S Id;
  test : Id -> EffectProgram.program S bool Id;
  write : Id -> EffectProgram.program S unit Id
}.
Arguments cache {S Id} _.
Arguments cleanup {S Id} _.
Arguments test {S Id} _.
Arguments write {S Id} _.

Section Prepare.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation b := (cache c).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation W := (world S Id).
  Local Notation removal := (cleanup c).
  Local Notation reg := (CachePlain.plain p (chars b)).
  Local Notation q := (CacheProfile.profile p).
  Local Notation dec := (dispose p).

  Definition public : profile S Id Id := {|
    acquire := λ name,related (added b name);
    field := module_dict b;
    has_builtins := λ d,related (test c d);
    install := λ d,related (write c d);
    retain := succeed;
    remove := ModuleRemoval.remove (RemovalProgram.plain p removal);
    release := release_value (module_ops reg)
  |}.

  Definition counted : profile W Id Id := {|
    acquire := add_ref (insertion b);
    field := λ w,module_dict b w.1;
    has_builtins := observe (λ _,None) (test c) (λ _,None);
    install := observe (λ _,None) (write c) (λ _,None);
    retain := observe Some (λ d,ret d) (λ _,None);
    remove := RemovalProgram.handler p removal;
    release := release_value (module_ops q)
  |}.

  Lemma linked : initializes b -> links public counted.
  Proof.
    intros Hinit. constructor.
    - intros name. exact (proj1 (track_accounted None Some _ _) (added_ok b Hinit name)).
    - done.
    - intros d. exact (track_answer (λ _,None) (test c) d).
    - intros d. exact (track_answer (λ _,None) (write c) d).
    - intros d. exact (track_answer Some (λ d,ret d) d).
    - apply track_handler.
    - apply consume_one.
  Qed.

  Definition check d := EffectProgram.bind (test c d)
    (λ flag, if flag then ret tt else write c d).

  Definition guarded_call name d := run_failure
    (EffectProgram.bind (check d) (λ _,ret d)) (RemovalProgram.recover p removal name).

  Lemma check_ok d : implements (ensure public d) (check d).
  Proof.
    apply EffectProgram.bind_ok; first apply related_ok.
    intros [|]; [apply ret_ok|apply related_ok].
  Qed.

  Lemma guarded_ok name d :
    implements (guarded public name d) (guarded_call name d).
  Proof.
    apply failure_ok; last apply RemovalProgram.recover_ok.
    apply EffectProgram.bind_ok; [apply check_ok|intros [];apply ret_ok].
  Qed.

  (* The total function has a default for an absent field. The two
     builder conditions below rule it out whenever the read is reached. *)
  Definition after_add name obj s :=
    cleanup_with dec obj (guarded_call name (default obj (module_dict b s obj))) s.
  Definition run name := EffectProgram.bind (added b name) (after_add name).

  Lemma obtain_ok name obj s d :
    module_dict b s obj = Some d ->
    effect_at (obtain public name obj) s (after_add name obj s).1 (after_add name obj s).2.
  Proof.
    intros Hd out t. unfold after_add. rewrite Hd.
    pose proof (EffectProgram.cleanup_ok dec obj _ _ (guarded_ok name d) s out t) as Hrun.
    split.
    - intros (x & Hx & Hdrop). change (module_dict b s obj = Some x) in Hx.
      rewrite Hd in Hx. injection Hx as <-. by apply Hrun.
    - intros Hout. exists d. split; first done. by apply Hrun.
  Qed.

  Hypothesis Hinit : initializes b.
  Hypothesis Hkeep : keeps_module b.

  Theorem readable_public : readable public.
  Proof.
    intros name obj s t [Hout Ht]. apply (added_has b Hinit Hkeep name s).
    rewrite Hout Ht. by destruct (added b name s).
  Qed.

  Corollary readable_counted : readable counted.
  Proof. exact (NamespaceLedger.readable_counted _ _ (linked Hinit) readable_public). Qed.

  Theorem run_ok name : implements (namespace public name) (run name).
  Proof.
    intros s. unfold run,EffectProgram.bind.
    have Hadded := related_ok (added b name) s.
    destruct (added b name s) as [[obj|e] u] eqn:Ha; simpl in Hadded.
    - destruct (added_has b Hinit Hkeep name s obj u Ha) as [d Hd].
      exact (chain_success_at _ (obtain public name) _ _ _ _ _ Hadded (obtain_ok name obj u d Hd)).
    - exact (chain_error_at _ (obtain public name) _ _ _ Hadded).
  Qed.
End Prepare.
