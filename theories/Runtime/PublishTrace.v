From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram ModulePublish PublishProgram
  ExecScene ByteScene PublishScene.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.

Definition compiles k := match k with
  | FilenameFailure | ArenaFailure | Denied | Malformed | GenerationFailure => false
  | _ => true
  end.

Definition executes k := match k with WrongEncoding => false | _ => compiles k end.

Definition outcome k := match k with
  | FilenameFailure | WrongEncoding => Raised decode_error
  | ArenaFailure | GenerationFailure | Traceback => Raised initial_error
  | Denied | Malformed => Raised bad_metadata
  | SelfResult => Returned replace
  | _ => Returned module_id
  end.

Definition compilation k :=
  let err := if compiles k then None else pending (outcome k) in
  [FileBytes (raw k)] ++
  match k with
  | FilenameFailure => []
  | ArenaFailure => [OpenArena;Drop old_path err]
  | _ =>
    [OpenArena;AuditSource (source k) old_path] ++
    (if inserts k then [Insert table key module_id] else []) ++
    (match k with Denied => [] | Malformed => [ParseSource] | _ => [ParseSource;EmitCode] end) ++
    [RecycleArena err;Drop old_path err]
  end.

Definition namespace k :=
  [Probe table key] ++
  (match k with Fresh => [Allocate key;Insert table key module_id] | _ => [] end) ++
  [Contains dict] ++
  (match k with SharedInput => [] | _ => [SetBuiltins dict] end) ++
  [Drop module_id None;Resolve;Fixup (dict,key,old_path,None,external);
   Drop external None;Drop fixed None;Evaluate (generated k) dict].

Definition imported k :=
  let err := pending (outcome k) in
  [NameBytes (raw k)] ++
  (if executes k then namespace k ++
    (match k with
     | Traceback => [Remove table key]
     | _ => [Drop (match k with SelfResult => fixed | _ => temporary end) None;
             Probe table key;Drop table None]
     end) ++ [Drop dict err;Drop key err]
   else []) ++
  [Drop (generated k) err].

Definition trace k := compilation k ++ (if compiles k then imported k else []).

Definition last_slot k := match k with
  | Denied | Malformed | Fresh | AuditInsert | SharedInput => CacheScene.Old
  | _ => CacheScene.Missing
  end.
Definition final k := Stage (execution k) (last_slot k)
  (inserts k || executes k) (executes k) (executes k) (trace k).

Theorem recorded k :
  PublishProgram.run (compiler k) executor (argument k) (initial k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Theorem counted k rs out t :
  publish (PublishProgram.counted (compiler k) executor) (argument k) (initial k,rs) out t ↔
  out = outcome k ∧ t = (final k,register rs (issued Some (outcome k))).
Proof. apply exact_counted; [apply initialized|apply readable|apply decoded|apply recorded]. Qed.

Corollary partial :
  compilation FilenameFailure = [FileBytes encoded] ∧
  compilation ArenaFailure = [FileBytes encoded;OpenArena;Drop old_path (Some initial_error)] ∧
  trace Denied = [FileBytes encoded;OpenArena;AuditSource (source Denied) old_path;
    Insert table key module_id;RecycleArena (Some bad_metadata);Drop old_path (Some bad_metadata)] ∧
  slot (final Denied) = CacheScene.Old.
Proof. done. Qed.

Corollary differently_decoded :
  trace WrongEncoding = [FileBytes invalid;OpenArena;AuditSource (source WrongEncoding) old_path;
    ParseSource;EmitCode;RecycleArena None;Drop old_path None;NameBytes invalid;
    Drop code (Some decode_error)].
Proof. done. Qed.

Corollary effects_after_read :
  slot (final CodeRetired) = CacheScene.Missing ∧ outcome CodeRetired = Returned module_id ∧
  slot (final SelfResult) = CacheScene.Missing ∧ outcome SelfResult = Returned (generated SelfResult).
Proof. done. Qed.

Corollary retained_alias rs out t :
  publish (PublishProgram.counted (compiler SelfResult) executor) (argument SelfResult)
    (initial SelfResult,rs) out t ->
  out = Returned replace ∧ t = (final SelfResult,rs ⊎ {[+ replace +]}) ∧
  In (Drop replace None) (history (final SelfResult)).
Proof.
  rewrite counted. intros [-> ->]. split; first done. split; first done.
  change (In (Drop replace None) (compilation SelfResult ++ imported SelfResult)).
  apply in_or_app. right. cbn. intuition discriminate.
Qed.
