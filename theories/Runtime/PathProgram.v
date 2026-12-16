From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Modules ImportCache
  CacheProgram CacheLedger CacheProfile CachePlain CacheBuilder NamespaceProgram ExecProgram
  ScopedCall PathLedger PathDecode.

Record callbacks (S Id : Type) := {
  objects : ExecProgram.callbacks S Id;
  decode_file : text -> EffectProgram.program S Id Id;
  derive : Id * Id -> EffectProgram.program S Id Id;
  dismiss : Id -> S -> S
}.
Arguments objects {S Id} _.
Arguments decode_file {S Id} _.
Arguments derive {S Id} _.
Arguments dismiss {S Id} _.

Section Paths.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation obj := (objects c).
  Local Notation b := (NamespaceProgram.cache (setup obj)).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation get := (bootstrap obj).
  Local Notation reg := (CachePlain.plain p (chars b)).
  Local Notation q := (CacheProfile.profile p).
  Local Notation W := (world S Id).

  Definition public : profile S Id Id := {|
    filesystem := λ raw,related (decode_file c raw);
    external := related get;
    infer := λ a,related (derive c a);
    clear := λ e s t,t = dismiss c e s;
    release := release_value (module_ops reg)
  |}.

  Definition counted : profile W Id Id := {|
    filesystem := observe Some (decode_file c) (λ _,None);
    external := observe Some (λ _ : unit,get) (λ _,None) tt;
    infer := observe Some (derive c) (λ _,None);
    clear := λ e w t,t = (dismiss c e w.1,w.2);
    release := release_value (module_ops q)
  |}.

  Lemma linked : links public counted.
  Proof.
    constructor.
    - intros raw. exact (track_answer Some (decode_file c) raw).
    - exact (track_answer Some (λ _ : unit,get) tt).
    - intros a. exact (track_answer Some (derive c) a).
    - intros. cbn [clear public counted]. by split; [intros [= -> ->]|intros [-> ->]].
    - apply consume_one.
  Qed.

  Definition direct (path : option text) :=
    match path with
    | Some raw => EffectProgram.bind (decode_file c raw) (λ x,ret (Some x))
    | None => ret None
    end.

  Definition ask cached := run_scoped get (λ ext,derive c (cached,ext)) (dispose p).
  Definition guessed cached := EffectProgram.attempt (λ _,true) (dismiss c) (ask cached).
  Definition run (a : option text * option Id) :=
    match a.1,a.2 with None,Some x => guessed x | path,_ => direct path end.

  Lemma direct_ok path : implements (decode public path) (direct path).
  Proof.
    destruct path as [raw|]; last apply ret_ok.
    apply EffectProgram.bind_ok; [apply related_ok|intros;apply ret_ok].
  Qed.

  Lemma guessed_ok x : implements (guess public x) (guessed x).
  Proof.
    apply attempt_ok, scoped_ok; [apply related_ok|intros;apply related_ok].
  Qed.

  Theorem run_ok a : implements (source public a) (run a).
  Proof.
    destruct a as [[raw|] [x|]]; cbn [source run fst snd];
      first [apply direct_ok|apply guessed_ok].
  Qed.

  (* Failures from method lookup and from source inference have
     distinct cleanup orders. The bootstrap reference is held only
     in the latter case. *)
  Lemma missing_external cached s e t :
    get s = (Raised e,t) ->
    guessed cached s = (Returned None,dismiss c e t).
  Proof.
    intros Hget. by rewrite /guessed /EffectProgram.attempt /recover /ask /run_scoped
      /EffectProgram.bind Hget.
  Qed.

  Lemma failed_inference cached s ext u e t :
    get s = (Returned ext,u) -> derive c (cached,ext) u = (Raised e,t) ->
    guessed cached s = (Returned None,dismiss c e (dispose p ext (Some e) t)).
  Proof.
    intros Hget Hinfer. by rewrite /guessed /EffectProgram.attempt /recover /ask /run_scoped
      /EffectProgram.bind /cleanup_with Hget Hinfer.
  Qed.
End Paths.
