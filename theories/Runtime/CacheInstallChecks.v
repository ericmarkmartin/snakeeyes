From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result CacheBuilderRun CacheInstallScene.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.

Local Notation key := CacheScene.name.
Local Notation table := CacheScene.primary.
Local Notation old := CacheScene.original.
Local Notation fresh := CacheScene.replacement.
Local Notation foreign := CacheScene.transient.

Definition outcome k : api_result nat nat :=
  match k with
  | Existing | HitRemoved => Returned old
  | BadInput => Raised CacheScene.type_error
  | LookupFailure => Raised CacheScene.key_error
  | OutOfMemory => Raised CacheScene.init_error
  | WriteFailure => Raised CacheScene.flag_error
  | _ => Returned fresh
  end.

Definition final_slot k :=
  match k with
  | BadInput | LookupFailure | HitRemoved | Evicted => CacheScene.Missing
  | OutOfMemory | WriteFailure => CacheScene.Brief
  | Replaced | Existing => CacheScene.Old
  | _ => CacheScene.New
  end.

Definition made k :=
  match k with
  | BadInput | LookupFailure | OutOfMemory | Existing | HitRemoved => false
  | _ => true
  end.

Definition read route := [DecodeName; Query route table].
Definition store := WriteEntry table key fresh.
Definition drop x := Release x None.
Definition unwind x e := Release x (Some e).
Definition install := [Construct; store; drop key].

(* These schedules include the name release on every decoded path.
   A table or key returned by lookup has a separate occurrence. *)
Definition expected k :=
  match k with
  | BadInput => [DecodeName]
  | Recovered | Absent => read true ++ install
  | Existing => read true ++ [drop key]
  | HitRemoved => read false ++ [drop key]
  | NonModule | Evicted | Replaced => read true ++ [drop foreign] ++ install
  | StoredNone => read true ++ [drop CacheScene.none_value] ++ install
  | NameAlias => read true ++ [drop key] ++ install
  | TableAlias => read true ++ [drop table] ++ install
  | LookupFailure => read true ++ [unwind key CacheScene.key_error]
  | OutOfMemory => read true ++ [drop foreign; Construct; unwind key CacheScene.init_error]
  | WriteFailure => read true ++ [drop foreign; Construct; store;
      unwind fresh CacheScene.flag_error; unwind key CacheScene.flag_error]
  end.

Definition final k := Scene k (final_slot k) (made k) (expected k).

Theorem recorded k : bytes operations (input k) (start k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.
