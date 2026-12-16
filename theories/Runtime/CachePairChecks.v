From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result CachePair CachePairScene.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Runtime.CacheInstallChecks.
Import ListNotations.
Local Open Scope list_scope.

Local Notation table := CacheScene.primary.
Local Notation fresh := CacheScene.replacement.
Local Notation other := CacheScene.original.
Local Notation none := CacheScene.none_value.
Local Notation err := CacheScene.key_error.

Definition outcome k : api_result (option nat) nat :=
  match k with
  | Same => Returned (Some fresh)
  | Other | AtRelease => Returned (Some other)
  | PythonNone => Returned (Some none)
  | KeyAsValue => Returned (Some key)
  | Missing | SecondSwap | SecondDelete => Returned None
  | KeyError | SecondError => Raised err
  | Invalid => Raised CacheScene.type_error
  end.

Definition final_slot k :=
  match k with
  | Same => CacheScene.New
  | Other | SecondSwap => CacheScene.Old
  | PythonNone | AtRelease => CacheScene.Blocked
  | KeyAsValue => CacheScene.Brief
  | _ => CacheScene.Missing
  end.

Definition read_event := CacheScene.Read true table.
Definition drop x := CacheScene.Release x None.
Definition unwind x := CacheScene.Release x (Some err).
Definition hit := [read_event; drop table].
Definition checked x := hit ++ [CacheScene.Spec x; CacheScene.Flag none; drop none].
Definition stable x := checked x ++ hit ++ [drop x; drop fresh].

(* In the second-read error case the inner occurrence is released
   before trimming the traceback. The C temporary survives until
   after trimming. Both releases see the same pending exception. *)
Definition expected k :=
  match k with
  | Invalid => []
  | Same => stable fresh
  | Other | AtRelease => stable other
  | KeyAsValue => hit ++ [CacheScene.Spec key] ++ hit ++ [drop key; drop fresh]
  | Missing | PythonNone => hit ++ [drop fresh]
  | KeyError => [read_event; unwind table; unwind fresh]
  | SecondSwap => checked fresh ++ hit ++ [drop other; drop fresh; drop fresh]
  | SecondDelete => checked fresh ++ hit ++ [drop fresh; drop fresh]
  | SecondError => checked fresh ++
      [read_event; unwind table; unwind fresh; CacheScene.Trim err; unwind fresh]
  end.

Definition final k :=
  Scene k (reset (CacheInstallChecks.final (initial k)) (final_slot k)) (expected k).

Theorem recorded k : run_both operations (input k) key (start k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

(* A successful read is not a certificate of the mapping after the
   caller's cleanup. A clean miss need not mean the slot is empty. *)
Theorem release_mutates :
  run_both operations (input AtRelease) key (start AtRelease) =
    (Returned (Some other),final AtRelease) ∧
  CacheScene.value (slot (final AtRelease)) = Some none.
Proof. split; [exact (recorded AtRelease)|done]. Qed.

Theorem replaced_on_recheck :
  run_both operations (input SecondSwap) key (start SecondSwap) =
    (Returned None,final SecondSwap) ∧
  CacheScene.value (slot (final SecondSwap)) = Some other.
Proof. split; [exact (recorded SecondSwap)|done]. Qed.
