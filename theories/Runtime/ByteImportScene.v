From Stdlib Require Import List String Bool ZArith ssreflect.
From stdpp Require Import list numbers decidable.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata WideText Codecs
  StatefulDecode UTF8Roundtrip CacheProgram CacheScene ImportSurface ImportScene
  ByteImportRunner.
Import ListNotations.
Local Open Scope list_scope.

Inductive history_case :=
  | Encoded (k : scenario)
  | DecodeError | Repaired | Rejected | LastOwner.

Definition encoded := Metadata.ascii "_snakeeyes_direct"%string.
Definition invalid : text := [255%Z].
Definition input k :=
  match k with DecodeError | Repaired => invalid | _ => encoded end.
Definition initial k :=
  begin_case (match k with Encoded scenario => scenario | _ => Ordinary Empty end).
Definition repaired k := match k with Repaired => true | _ => false end.

(* Decoding can execute a replacement handler that supplies a name
   and installs its module before the very first table probe. *)
Definition decode k (bytes : text) s : api_result nat nat * state :=
  if bool_decide (bytes = encoded) then (Returned name,s)
  else if bool_decide (bytes = invalid) && repaired k then
    (Returned name,State (plan s) (install (cache s) New) (imports s))
  else (Raised type_error,s).

Definition failure key s : api_result nat nat * state :=
  (Raised init_error,log s (Loading key (time s) (slot s)) (slot s)).
Definition temporary key s : api_result nat nat * state :=
  (Returned transient,log s (Loading key (time s) (slot s)) (slot s)).

(* The uninstalled loader result has just two owning occurrences
   after selection. The first release leaves the caller's root alive,
   the second invokes the finalizer. This schedule starts with no
   external owner of [transient]. *)
Definition dropped_result events :=
  existsb (λ ev,match ev with
    | Release x None => Nat.eqb x transient
    | _ => false
    end) events.
Definition retire_last x err s :=
  let t := retire x err s in
  if Nat.eqb x transient && dropped_result (history (cache s))
  then State (plan t) (install (cache t) New) (imports t) else t.

Definition finalizer_ops : CacheProgram.program state nat := {|
  mapping := mapping operations; exact := exact operations;
  null_object := none_value; spec_name := spec_key; flag_name := flag_key;
  query := query operations; attribute := attribute operations;
  evaluate := evaluate operations; invoke := invoke operations;
  dispose := retire_last; prune := prune operations
|}.

Definition custom ops load : ImportSurface.callbacks state nat := {|
  cache_ops := ops; notify := auditor; fetch := load;
  spelling := spelling services
|}.

Definition fixture k : source state nat := {|
  callbacks := match k with
    | LastOwner => custom finalizer_ops temporary
    | Rejected => custom operations failure
    | _ => services
    end;
  decode_name := decode k;
  strict := λ _,negb (repaired k)
|}.

Lemma correct k : lawful (fixture k).
Proof.
  intros bytes s x t. change (decode_name (fixture k)) with (decode k). unfold decode.
  case_bool_decide as Hraw.
  - subst bytes. intros [= <- <-]. exists encoded. split; first by destruct k.
    split; [apply all_codepoints; by vm_compute|by intros].
  - case_bool_decide as Hbad; last discriminate.
    subst bytes. destruct k; try discriminate. intros [= <- <-].
    exists encoded. split; first done. split; first by apply all_codepoints; vm_compute.
    intros [Hstrict|Hvalid]; first discriminate.
    exfalso. apply (malformed_utf8 invalid) in Hvalid; done.
Qed.
