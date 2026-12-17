From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  VectorArguments Evaluation ProductDrop ExtendLoan ScopedCall GuardProgram
  CacheProgram CacheLedger RunLedger RegisteredDrop ExtendedVector ExtendedVectorLedger.

Record callbacks (S Id : Type) := {
  new_tuple : nat -> EffectProgram.program S Id Id;
  allocate : nat -> S -> bool * S;
  fill : Id -> list Id -> list Id -> S -> S;
  drop : Id -> option Id -> S -> S;
  deallocate : nat -> S -> S
}.
Arguments new_tuple {S Id} _.
Arguments allocate {S Id} _.
Arguments fill {S Id} _.
Arguments drop {S Id} _.
Arguments deallocate {S Id} _.

Section Program.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation W := (world S Id).
  Local Notation no := (λ _,None).

  Definition public : profile S Id Id := {|
    create := λ n,related (new_tuple c n);
    reserve := λ n s ok u,(ok,u) = allocate c n s;
    populate := λ x ks vs u t,t = fill c x ks vs u;
    release := EffectProgram.released (drop c);
    free := λ n u t,t = deallocate c n u
  |}.

  Definition counted : profile W Id Id := {|
    create := observe Some (new_tuple c) no;
    reserve := λ n w ok u,(ok,u.1) = allocate c n w.1 ∧ u.2 = w.2;
    populate := λ x ks vs u t,t = (fill c x ks vs u.1,u.2);
    release := EffectProgram.released (RegisteredDrop.counted Some (drop c));
    free := λ n u t,t = (deallocate c n u.1,u.2)
  |}.

  (* [allocate] and [fill] change the storage and history projected
     by S. Neither changes the ledger of externally owned objects. *)
  Lemma linked : links public counted.
  Proof.
    constructor.
    - exact (track_answer Some (new_tuple c)).
    - intros a x s rs [[n|]|e] t ts; last by rewrite /place; split; [intros []|intros [[] _]].
      + rewrite /place /= !right_id. split.
        * intros [-> ([u us] & [Hr ->] & [= -> ->])].
          split; [split; [done|by exists u]|done].
        * intros [[-> (u & Hr & ->)] ->]. split; first done. by exists (u,rs).
      + by rewrite /place /= !right_id.
    - exact (consume Some (drop c)).
    - exact (consume no (λ n _,deallocate c n)).
  Qed.

  Variable a : vector_args Id.
  Local Notation width := (length (vector_values a)).
  Local Notation count := (length (vector_keys a)).

  Definition arrange names : EffectProgram.program S (option nat) Id :=
    λ s,match allocate c width s with
    | (false,u) => (Returned None,u)
    | (true,u) => (Returned (Some width),fill c names (vector_keys a) (vector_values a) u)
    end.

  Lemma arrange_ok names : implements (place public a names) (arrange names).
  Proof.
    intros s [[n|]|e] t; rewrite /place /arrange /=.
    - split.
      + intros [-> (u & <- & ->)]. done.
      + destruct (allocate c width s) as [[|] u] eqn:Hr; last by intros [Hbad _].
        intros [[= ->] ->]. split; first done. by exists u.
    - destruct (allocate c width s) as [[|] u]; split; try discriminate; try by intros [Hbad _].
      + by intros [= ->].
      + by intros [_ ->].
    - destruct (allocate c width s) as [[|] u]; split; [intros []|by intros [Hbad _]|intros []|by intros [Hbad _]].
  Qed.

  Definition acquire := run_extend pair (drop c) (new_tuple c count) arrange.
  Definition dispose := drop_pair (drop c) (drop_opt (λ n _,deallocate c n)).

  Lemma acquire_ok : implements (ExtendedVector.acquire public a) acquire.
  Proof. apply extend_ok; [done|apply related_ok|apply arrange_ok]. Qed.

  Lemma dispose_ok token e s t : close public token e s t ↔ t = dispose token e s.
  Proof. apply pair_ok; first done. by apply optional_ok. Qed.

  Variable f : Id -> EffectProgram.program S Id Id.

  Definition call (token : storage Id) : EffectProgram.program S (option Id) Id :=
    match token.2 with
    | None => ret None
    | Some _ => EffectProgram.bind (f token.1) (λ x,ret (Some x))
    end.
  Definition run := run_scoped acquire call dispose.

  Theorem run_ok use :
    (∀ x,implements (use x) (f x)) ->
    implements (evaluate public a use) run.
  Proof.
    intros Huse. apply bind_ok; first apply acquire_ok.
    intros token s.
    have Hcall : implements (body use token) (call token).
    { destruct token as [n [amount|]]; last apply ret_ok.
      apply bind_ok; [apply Huse|intros;apply ret_ok]. }
    apply (cleanup_at _ _ _ _ _ _ _ (Hcall s)). apply dispose_ok.
  Qed.

  Theorem exact_counted use use_counted :
    (∀ x,implements (use x) (f x)) ->
    (∀ x,Ledger.tracks ∅ (issued_roots Some) (use x) (use_counted x)) ->
    ∀ s rs out t,run s = (out,t) ->
    ∀ r after,evaluate counted a use_counted (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued id out)).
  Proof.
    intros Hf Huse. exact (exact_run None id _ _ _
      (track_evaluate public counted linked a use use_counted Huse) (run_ok use Hf)).
  Qed.

  Lemma no_storage s names u t :
    new_tuple c count s = (Returned names,u) ->
    allocate c width u = (false,t) ->
    run s = (Returned None,drop c names None t).
  Proof.
    intros Hn Hr. by rewrite /run /run_scoped /acquire /run_extend
      /EffectProgram.bind Hn /guard /arrange Hr.
  Qed.

  Lemma installed s names u v out t :
    new_tuple c count s = (Returned names,u) ->
    allocate c width u = (true,v) ->
    f names (fill c names (vector_keys a) (vector_values a) v) = (out,t) ->
    run s = (match out with Raised e => Raised e | Returned x => Returned (Some x) end,
             deallocate c width (drop c names (pending out) t)).
  Proof.
    intros Hn Hr Hf. rewrite /run /run_scoped /acquire /run_extend
      /EffectProgram.bind Hn /guard /arrange Hr /ret /cleanup_with /call /= /EffectProgram.bind Hf.
    by destruct out.
  Qed.
End Program.
