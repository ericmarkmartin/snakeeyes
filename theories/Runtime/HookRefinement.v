From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects OnError EffectProgram Text
  EffectRefinement HookBody HookFrame HookFetch IteratorAcquisition.

Section Hooks.
  Context {W O E : Type}.
  Variable p q : profile W O E.

  Record compatible := {
    from_ok : refines (allocate p) (allocate q);
    environment_ok : refines (context p) (context q);
    fetch_ok : ∀ b,refines (fetch p b) (fetch q b);
    invoke_ok : ∀ a,refines (invoke p a) (invoke q a);
    probe_ok : ∀ name,refines (probe p name) (probe q name);
    missing_ok : ∀ name s e t,missing p name s e t -> missing q name s e t;
    drop_ok : subrelease (release p) (release q)
  }.
  Variable H : compatible.

  Lemma use_refines a : refines (run_hook p a) (run_hook q a).
  Proof.
    apply refines_chain; first apply (invoke_ok H).
    intros x. apply refines_chain.
    - apply refines_cleanup; [apply (drop_ok H)|apply refines_same].
    - intros []. apply refines_chain; first apply (probe_ok H).
      intros [v|]; [apply refines_same|apply refines_reject,(missing_ok H)].
  Qed.

  Theorem name_refines name : refines (import_name p name) (import_name q name).
  Proof.
    apply refines_chain; first apply (from_ok H).
    intros xs. apply refines_cleanup; first apply (drop_ok H).
    apply refines_chain; first apply (environment_ok H).
    intros pair. have Hrelease := refines_drain _ _ (drop_ok H).
    apply refines_chain.
    { apply refines_guard; [exact Hrelease|apply (fetch_ok H)]. }
    intros f. apply refines_cleanup; [exact Hrelease|apply use_refines].
  Qed.

  Theorem bytes_refines (first second : text -> effect W O E) input :
    refines (first input) (second input) ->
    refines (import_bytes p first input) (import_bytes q second input).
  Proof.
    intros Hd. apply refines_chain; first done.
    intros name. apply refines_cleanup; [apply (drop_ok H)|apply name_refines].
  Qed.
End Hooks.

Section Details.
  Context {W O E : Type}.

  Lemma pair_refines which (initial first : effect W O E)
      (read lookup : O -> effect W O E) (drop release : O -> option E -> W -> W -> Prop) :
    subrelease drop release -> refines initial first ->
    (∀ x,refines (read x) (lookup x)) ->
    refines (acquire which drop initial read) (acquire which release first lookup).
  Proof.
    intros Hd Hi Hr. apply refines_chain; first done.
    intros x. apply refines_chain; [by apply refines_guard|intros; apply refines_same].
  Qed.

  Lemma lookup_refines dict (item attr get field : O -> effect W O E)
      (explain report : O -> E -> W -> E -> W -> Prop) b :
    refines (item b) (get b) -> refines (attr b) (field b) ->
    (∀ old s e t, explain b old s e t -> report b old s e t) ->
    refines (select dict item attr explain b) (select dict get field report b).
  Proof.
    intros Hi Ha He s out t. unfold select. destruct (dict s b); last apply Ha.
    destruct out as [f|e]; first by rewrite !checked_returned; apply Hi.
    rewrite !checked_raised.
    intros [[_ Hbad]|(old & u & Hraw & _ & Hwhy)]; first discriminate.
    right. exists old,u. split; [by apply Hi|split; [done|by apply He]].
  Qed.
End Details.
