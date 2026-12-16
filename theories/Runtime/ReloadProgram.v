From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Modules ImportCache
  CacheProgram CacheProfile CachePlain CacheBalance CacheRunner CacheLedger HookBody
  HookLedger HookProgram HookReload ReloadLedger.

Record callbacks (S Id : Type) := {
  imports : HookProgram.callbacks S Id;
  library_key : Id;
  decode : text -> EffectProgram.program S Id Id;
  reload_method : Id * Id -> EffectProgram.program S Id Id
}.
Arguments imports {S Id} _.
Arguments library_key {S Id} _.
Arguments decode {S Id} _.
Arguments reload_method {S Id} _.

Section Program.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation h := (imports c).
  Local Notation p := (cache_ops h).
  Local Notation chars := (spelling h).
  Local Notation reg := (plain p chars).
  Local Notation other := (CacheProfile.profile p).
  Local Notation W := (world S Id).
  Local Notation observed f := (observe Some f (λ _,None)).

  Definition public : profile S Id Id := {|
    identifier := library_key c;
    read := get_module reg;
    load := import_bytes (HookProgram.public h) (λ raw,related (decode c raw)) library_name;
    call := λ a,related (reload_method c a);
    release := release_value (module_ops reg)
  |}.

  Definition counted : profile W Id Id := {|
    identifier := library_key c;
    read := get_module other;
    load := import_bytes (HookProgram.counted h) (observed (decode c)) library_name;
    call := observed (reload_method c);
    release := release_value (module_ops other)
  |}.

  Theorem linked : links public counted.
  Proof.
    constructor.
    - exact (track_runner id (get p (library_key c)) _ _
        (get_plain p chars _) (get_ok p _) (get_balance p _)).
    - exact (track_bytes _ _ (HookProgram.linked h) (λ raw,related (decode c raw))
        (observed (decode c)) library_name (track_answer Some (decode c) library_name)).
    - intros a. exact (track_answer Some (reload_method c) a).
    - exact (consume_one p chars).
  Qed.

  Definition first := import_name (HookProgram.public h).
  Definition first_counted := import_name (HookProgram.counted h).
  Definition import_then_reload := through public first.
  Definition counted_then_reload := through counted first_counted.

  Theorem track_both key :
    Ledger.tracks ∅ (issued_roots Some) (import_then_reload key) (counted_then_reload key).
  Proof.
    exact (track_through _ _ linked key first first_counted
      (track_name _ _ (HookProgram.linked h) key)).
  Qed.
End Program.
