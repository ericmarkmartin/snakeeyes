From Stdlib Require Import List String Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Text Metadata CacheProgram
  CompilerStages CompilerProgram ModulePublish PublishProgram ExecScene ByteScene.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive scenario :=
  | FilenameFailure | ArenaFailure | Denied | Malformed | GenerationFailure
  | WrongEncoding | Fresh | AuditInsert | CodeRetired | Traceback | SelfResult | SharedInput.

(* These are services for specific test schedules. They model the
   observable events while keeping parsing external. *)
Definition source k :=
  match k with
  | Denied => ascii "deny()"
  | Malformed => ascii "x ="
  | GenerationFailure => ascii "return"
  | CodeRetired => ascii "remember()"
  | Traceback => ascii "remember(); raise LookupError('publish test')"
  | SelfResult => ascii "remember(); publish_code()"
  | SharedInput => encoded
  | _ => ascii "pass"
  end.
Definition raw k := match k with WrongEncoding => invalid | _ => encoded end.
Definition argument k : inputs := (source k,raw k).
Definition generated k := match k with SelfResult => replace | _ => code end.
Definition execution k := match k with
  | Traceback => CodeError
  | SelfResult => AfterLookup
  | SharedInput => Present
  | _ => Create
  end.
Definition inserts k := match k with
  | Denied | Malformed | AuditInsert | CodeRetired | Traceback | SelfResult => true
  | _ => false
  end.
Definition initial k := match execution k with
  | Present => start Present
  | mode => Stage mode CacheScene.Missing false false false []
  end.

(* A compile audit callback can populate the module cache even when
   it then raises an exception. No namespace preparation has run yet. *)
Definition audit k (a : CompilerStages.source nat) s :=
  let logged := emit s (AuditSource a.1 a.2) in
  let next := if inserts k then
    Stage (plan logged) CacheScene.Old true false (resolved logged)
      (history logged ++ [Insert table key module_id])
    else logged in
  (match k with Denied => Raised bad_metadata | _ => Returned tt end,next).

Definition stage_reply {A} (ok : A) (err : nat) (fails : bool) mark s :=
  (if fails then Raised err else Returned ok,emit s mark).

(* CodeRetired models a weak observer running on the final release.
   Traceback and SelfResult retain another occurrence at this point. *)
Definition release k x err s :=
  let t := ExecScene.release x err s in
  match k with
  | CodeRetired => if Nat.eqb x code then update t CacheScene.Missing else t
  | _ => t
  end.

Definition compiler k : CompilerProgram.callbacks stage nat unit := {|
  decode_file := λ path,stage_reply old_path decode_error
    (match k with FilenameFailure => true | _ => false end) (FileBytes path);
  CompilerProgram.release := release k;
  reserve := stage_reply tt initial_error
    (match k with ArenaFailure => true | _ => false end) OpenArena;
  recycle := λ _ err s,emit s (RecycleArena err);
  report := audit k;
  parse_tree := λ _,stage_reply tt bad_metadata
    (match k with Malformed => true | _ => false end) ParseSource;
  produce := λ _,stage_reply (generated k) initial_error
    (match k with GenerationFailure => true | _ => false end) EmitCode
|}.

Definition executor := ByteScene.operations Plain.
Definition valid k (_ : world stage nat) co := co = generated k.

Lemma emitted k a s co t :
  CompilerProgram.run (compiler k) a s = (Returned co,t) -> co = generated k.
Proof. destruct k; by intros [= <-]. Qed.

Lemma ready k :
  ModulePublish.ready (PublishProgram.counted (compiler k) executor) (valid k).
Proof.
  intros a [s rs] co [t ts].
  destruct (CompilerProgram.run (compiler k) a s) as [out u] eqn:Hrun.
  intros Hmake. apply (CompilerProgram.exact_counted _ _ _ rs _ _ Hrun) in Hmake as [Heq _].
  subst out.
  exact (emitted k a s co u Hrun).
Qed.
