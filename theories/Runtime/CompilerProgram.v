From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text CacheProgram
  CacheLedger RunLedger RegisteredDrop ScopedCall CompilerStages CompilerLedger.

(* Each service includes all interpreter state changes. There is no
   purity assumption on filename decoding, analysis, emission or the
   two cleanup callbacks. The private tree type has no object roots. *)
Record callbacks (S Id T : Type) := {
  decode_file : text -> EffectProgram.program S Id Id;
  release : Id -> option Id -> S -> S;
  reserve : EffectProgram.program S unit Id;
  recycle : unit -> option Id -> S -> S;
  report : source Id -> EffectProgram.program S unit Id;
  parse_tree : source Id -> EffectProgram.program S T Id;
  produce : source Id * T -> EffectProgram.program S Id Id
}.
Arguments decode_file {S Id T} _.
Arguments release {S Id T} _.
Arguments reserve {S Id T} _.
Arguments recycle {S Id T} _.
Arguments report {S Id T} _.
Arguments parse_tree {S Id T} _.
Arguments produce {S Id T} _.

Section Program.
  Context {S T : Type} `{Countable Id}.
  Variable c : callbacks S Id T.
  Local Notation W := (world S Id).
  Local Notation close := (EffectProgram.released).
  Local Notation scalar := (λ _,None).

  Definition public : profile S Id Id T := {|
    filename := λ raw,related (decode_file c raw);
    retire := close (release c);
    open_arena := related (reserve c);
    close_arena := close (recycle c);
    notify := λ a,related (report c a);
    read_tree := λ a,related (parse_tree c a);
    write_code := λ a t,related (produce c (a,t))
  |}.

  Definition counted : profile W Id Id T := {|
    filename := observe Some (decode_file c) scalar;
    retire := close (RegisteredDrop.counted Some (release c));
    open_arena := observe scalar (λ _ : unit,reserve c) scalar tt;
    close_arena := close (RegisteredDrop.counted scalar (recycle c));
    notify := observe scalar (report c) scalar;
    read_tree := observe scalar (parse_tree c) scalar;
    write_code := λ a t,observe Some (produce c) scalar (a,t)
  |}.

  Lemma linked : links public counted.
  Proof.
    constructor.
    - intros raw. exact (track_answer Some (decode_file c) raw).
    - exact (consume Some (release c)).
    - exact (track_answer scalar (λ _ : unit,reserve c) tt).
    - exact (consume scalar (recycle c)).
    - intros a. exact (track_answer scalar (report c) a).
    - intros a. exact (track_answer scalar (parse_tree c) a).
    - intros a t. exact (track_answer Some (produce c) (a,t)).
  Qed.

  Definition generate a :=
    EffectProgram.bind (report c a) (λ _,EffectProgram.bind (parse_tree c a)
      (λ tree,produce c (a,tree))).
  Definition inside a := run_scoped (reserve c) (λ _,generate a) (recycle c).
  Definition with_file raw path := cleanup_with (release c) path (inside (raw,path)).
  Definition run (a : inputs) := EffectProgram.bind (decode_file c a.2) (with_file a.1).

  Lemma generate_ok a : implements (CompilerStages.generate public a) (generate a).
  Proof.
    apply EffectProgram.bind_ok; first apply related_ok. intros [].
    apply EffectProgram.bind_ok; [apply related_ok|intros;apply related_ok].
  Qed.

  Lemma file_ok raw path : implements (CompilerStages.with_file public raw path) (with_file raw path).
  Proof.
    apply cleanup_ok,scoped_ok; [apply related_ok|intros;apply generate_ok].
  Qed.

  Theorem run_ok a : implements (compile public a) (run a).
  Proof. apply EffectProgram.bind_ok; [apply related_ok|apply file_ok]. Qed.

  Theorem exact_counted a s rs out t :
    run a s = (out,t) ->
    ∀ r after,compile counted a (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof.
    exact (exact_run None Some _ _ _ (track_compile public counted linked a)
      (run_ok a) s rs out t).
  Qed.

  Lemma fields_ok cert :
    (∀ a s path u co t,decode_file c a.2 s = (Returned path,u) ->
      with_file a.1 path u = (Returned co,t) -> cert u path co t) ->
    fields public cert.
  Proof.
    intros Hfield a s path u co t Hfile Hgen.
    apply (file_ok _ _ u) in Hgen as [Hr Ht].
    apply (Hfield a s).
    - destruct Hfile as [Hx Hu]. rewrite Hx Hu. apply surjective_pairing.
    - rewrite Hr Ht. apply surjective_pairing.
  Qed.

  (* Failure to allocate an arena still releases the filename. A
     failed audit frees the arena first, with the same error pending. *)
  Lemma no_arena a s path u e t :
    decode_file c a.2 s = (Returned path,u) -> reserve c u = (Raised e,t) ->
    run a s = (Raised e,release c path (Some e) t).
  Proof.
    intros Hfile Hfail. by rewrite /run /with_file /inside /run_scoped
      /EffectProgram.bind Hfile /cleanup_with Hfail.
  Qed.

  Lemma rejected a s path u v e t :
    decode_file c a.2 s = (Returned path,u) -> reserve c u = (Returned tt,v) ->
    report c (a.1,path) v = (Raised e,t) ->
    run a s = (Raised e,release c path (Some e) (recycle c tt (Some e) t)).
  Proof.
    intros Hfile Hopen Hfail. by rewrite /run /with_file /inside /run_scoped /generate
      /EffectProgram.bind Hfile /cleanup_with Hopen Hfail.
  Qed.
End Program.
