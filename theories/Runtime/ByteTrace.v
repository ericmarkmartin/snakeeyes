From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram ByteExecution ByteProgram
  ByteAgreement ExecScene ExecTrace ByteScene.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.

Definition early k := match k with
  | BadName | BadCache | BadSource | BadSourceOnly => true
  | _ => false
  end.
Definition outcome k := if early k then Raised decode_error else ExecTrace.outcome (object_case k).

Definition before k := match k with
  | BadName => [NameBytes invalid]
  | _ => [NameBytes encoded] ++ match k with
    | Plain => []
    | Explicit => [FileBytes source_bytes]
    | BadSourceOnly => [FileBytes failed_bytes]
    | BadCache => [FileBytes failed_bytes]
    | Shared => [FileBytes encoded; FileBytes encoded]
    | _ => [FileBytes cache_bytes] ++ match k with
      | WithCache | BadMetadata => [FileBytes source_bytes]
      | BadSource => [FileBytes failed_bytes]
      | MissingHelper | NoBootstrap => [Resolve;ClearInference bad_metadata]
      | FailedInference =>
          [Resolve;InferSource cache_id external;Drop external (Some bad_metadata);
           ClearInference bad_metadata]
      | _ => [Resolve;InferSource cache_id external;Drop external None]
      end
    end
  end.

Definition source k := match k with
  | Plain | MissingHelper | FailedInference | NoBootstrap
  | BadName | BadCache | BadSource | BadSourceOnly => None
  | PythonNone => Some CacheScene.none_value
  | Shared => Some key
  | _ => Some source_id
  end.

Definition compiled k := match k with
  | Plain | Explicit | BadSourceOnly | BadCache | BadName => None
  | Shared => Some key
  | _ => Some cache_id
  end.

Definition selected k :=
  match source k with
  | Some x => x
  | None => match k with Plain => old_path | _ => new_path end
  end.

Definition body k :=
  let pat := object_case k in
  let fixup := Fixup (dict,key,selected k,compiled k,external) in
  if early k then [] else prepared pat ++ [Drop module_id None;Resolve] ++
    match k with
    | NoBootstrap => []
    | BadMetadata => [fixup;Drop external (Some bad_metadata)]
    | _ => [fixup;Drop external None] ++ evaluated pat
    end ++ [Drop dict (pending (outcome k))].

Definition released k :=
  let err := pending (outcome k) in
  match k with BadName => [] | _ => [Drop key err] end ++
  match source k with Some x => [Drop x err] | None => [] end ++
  match compiled k with Some x => [Drop x err] | None => [] end.

Definition trace k := before k ++ body k ++ released k.
Definition final k := Stage (object_case k)
  (match k with SourceRetired => CacheScene.Missing | _ => last_slot (object_case k) end)
  true true (negb (early k)) (trace k).

Theorem recorded k :
  ByteProgram.run (operations k) (argument k) (initial k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Theorem counted k rs out t :
  execute (ByteProgram.counted (operations k)) (argument k) (initial k,rs) out t ↔
    out = outcome k ∧ t = (final k,register rs (issued Some (outcome k))).
Proof. apply exact_counted; [apply initialized|apply readable|apply decoded|apply recorded]. Qed.

(* Both cases continue after the first lookup. A Python None is
   passed through verbatim. Suppressed inference lets the later
   caller select the filename in the updated world. *)
Corollary distinct_fallback :
  In (Fixup (dict,key,CacheScene.none_value,Some cache_id,external))
    (history (final PythonNone)) ∧
  In (Fixup (dict,key,new_path,Some cache_id,external))
    (history (final FailedInference)) ∧
  ¬ In (Fixup (dict,key,old_path,Some cache_id,external))
    (history (final FailedInference)).
Proof. cbn. intuition discriminate. Qed.

Corollary retired_after_read :
  outcome SourceRetired = Returned module_id ∧
  slot (final SourceRetired) = CacheScene.Missing ∧
  released SourceRetired = [Drop key None;Drop source_id None;Drop cache_id None].
Proof. done. Qed.

Corollary partial_release :
  released BadName = [] ∧
  released BadCache = [Drop key (Some decode_error)] ∧
  released BadSource = [Drop key (Some decode_error);Drop cache_id (Some decode_error)] ∧
  released BadSourceOnly = [Drop key (Some decode_error)].
Proof. done. Qed.

Corollary aliased rs out t :
  execute (ByteProgram.counted (operations Shared)) (argument Shared)
    (initial Shared,rs) out t ->
  out = Returned key ∧ t = (final Shared,rs ⊎ {[+ key +]}) ∧
  released Shared = [Drop key None;Drop key None;Drop key None].
Proof. intros Hrun. apply counted in Hrun as [-> ->]. done. Qed.
