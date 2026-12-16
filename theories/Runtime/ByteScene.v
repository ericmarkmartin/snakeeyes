From Stdlib Require Import List Bool ZArith ssreflect.
From stdpp Require Import list decidable.
From SnakeEyes.Runtime Require Import Result Text WideText Codecs CacheProgram CacheBuilder
  BuilderSuccess NamespaceProgram ExecProgram PathProgram ByteExecution ExecScene.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.
Local Open Scope list_scope.

Inductive scenario :=
  | Plain | Explicit | WithCache | BadName | BadCache | BadSource | BadSourceOnly
  | Guessed | PythonNone | MissingHelper | FailedInference | NoBootstrap
  | BadMetadata | SourceRetired | BadCode | Shared.

(* One generated wrapper per arity. BadCache and BadSource describe
   allocation failures, not an assumption that a filesystem decoder
   rejects every ill-formed UTF-8 sequence. *)
Definition spelling : text := [248%Z].
Definition encoded : text := [195%Z;184%Z].
Definition invalid : text := [255%Z].
Definition source_bytes : text := [115%Z].
Definition cache_bytes : text := [99%Z].
Definition failed_bytes : text := [33%Z].
Definition source_id := CacheScene.flag_value.
Definition cache_id := CacheScene.spec_key.
Definition decode_error := CacheScene.type_error.

Definition argument k : request nat :=
  (match k with BadName => invalid | _ => encoded end,code,
   match k with
   | Explicit | WithCache | BadCache | BadMetadata => Some source_bytes
   | BadSource | BadSourceOnly => Some failed_bytes
   | Shared => Some encoded
   | _ => None
   end,
   match k with
   | Plain | Explicit | BadSourceOnly => None
   | BadCache => Some failed_bytes
   | Shared => Some encoded
   | _ => Some cache_bytes
   end).

Definition object_case k := match k with
  | NoBootstrap => BootstrapError
  | BadMetadata => FixupError
  | BadCode => CodeError
  | Shared => Aliased
  | _ => Present
  end.
Definition initial k := start (object_case k).

Definition retire k x err s :=
  let t := release x err s in
  match k with
  | SourceRetired => if Nat.eqb x source_id then update t CacheScene.Missing else t
  | _ => t
  end.

Definition read_name (raw : text) s : api_result nat nat * stage :=
  (if bool_decide (raw = encoded) then Returned key else Raised decode_error,
   emit s (NameBytes raw)).
Definition contents (_ : stage) x :=
  if Nat.eqb x key then Some spelling
  else if Nat.eqb x source_id then Some source_bytes
  else if Nat.eqb x cache_id then Some cache_bytes else None.
Definition read_path (raw : text) s : api_result nat nat * stage :=
  (if bool_decide (raw = encoded) then Returned key
   else if bool_decide (raw = source_bytes) then Returned source_id
   else if bool_decide (raw = cache_bytes) then Returned cache_id
   else Raised decode_error,emit s (FileBytes raw)).

(* The first lookup can fail and change the world so that the
   independent lookup for metadata succeeds. The code filename is
   sampled between the two lookups when inference is suppressed. *)
Definition resolve k s :=
  match k,resolved s with
  | MissingHelper,false => (Raised bad_metadata,(bootstrap s).2)
  | _,_ => bootstrap s
  end.

Definition infer k (a : nat * nat) s : api_result nat nat * stage :=
  (match k with
   | FailedInference => Raised bad_metadata
   | PythonNone => Returned CacheScene.none_value
   | _ => Returned source_id
   end,emit s (InferSource a.1 a.2)).

Definition builder k := with_decoder (retire k) read_name contents.
Definition setup k := with_builder (builder k).
Definition object_ops k := with_resolver (setup k) (resolve k).
Definition operations k : PathProgram.callbacks stage nat := {|
  objects := object_ops k;
  decode_file := read_path;
  derive := infer k;
  dismiss := λ e s,emit s (ClearInference e)
|}.

Lemma initialized k : CacheBuilder.initializes (builder k).
Proof. exact ExecScene.initializes. Qed.

Lemma readable k : keeps_module (builder k).
Proof. exact ExecScene.readable. Qed.

Lemma decoded k : decodes (builder k).
Proof.
  intros raw s x t. change (translate (builder k)) with read_name.
  unfold read_name. case_bool_decide as Hraw; last discriminate.
  subst raw. intros [= <- <-]. exists spelling. split; first done.
  split; [apply all_codepoints;by vm_compute|done].
Qed.
