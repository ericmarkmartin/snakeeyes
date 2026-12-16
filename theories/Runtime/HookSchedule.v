From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CacheScene HookBody HookProgram
  HookRunner HookScene.

Definition outcome k :=
  match k with
  | Late | Standalone => Returned original
  | Alias => Returned name
  | HitNone => Returned none_value
  | MissingKey | BadItem | BadGlobals => Raised key_error
  | BadHash => Raised type_error
  | BadCall => Raised wait_error
  | BadAttribute => Raised flag_error
  | NoList | NoStandard | NoFake => Raised init_error
  end.

Definition final_slot k :=
  match k with
  | Late => New
  | Standalone | BadCall => Old
  | HitNone => Blocked
  | Alias => Key
  | _ => Missing
  end.

Definition arguments k := HookArgs (callable k) name (scope k) fromlist.
Definition finish k x := Drop x (pending (outcome k)).

(* The cache probe starts after the hook result's finalizer. The callable
   lives until after that probe. A failed call skips the probe entirely.
   A clean miss and a failed probe release the mapping under different
   indicators. *)
Definition invoked k :=
  [Called (arguments k)] ++
  match k with
  | BadCall => []
  | _ => [Drop (unused k) None; Probe true primary name;
           Drop primary (match k with BadHash => Some type_error | _ => None end)] ++
         match k with MissingKey => [Absent name] | _ => [] end
  end.

Definition acquired k :=
  (if by_item k then [GetItem (builtins k)] else [GetAttribute (builtins k)]) ++
  (match k with
   | BadItem => [ReplacedError (builtins k) type_error]
   | BadAttribute => []
   | _ => invoked k
   end) ++ [finish k (scope k); finish k (builtins k)] ++
  match k with BadItem | BadAttribute => [] | _ => [finish k (callable k)] end.

Definition trace k := [CreateList] ++
  match k with
  | NoList => []
  | _ =>
    (match k with
     | NoStandard => [LoadStandard]
     | NoFake => [LoadStandard; MakeGlobals (builtins k); finish k (builtins k)]
     | Standalone => [LoadStandard; MakeGlobals (builtins k)] ++ acquired k
     | BadGlobals => [ReadBuiltins (scope k); finish k (scope k)]
     | _ => [ReadBuiltins (scope k)] ++ acquired k
     end) ++ [finish k fromlist]
  end.

Definition final k := State (final_slot k) (trace k).

Theorem recorded k :
  run_import (fixture k) name start = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Inductive byte_case := Valid | MissingName | BadLookup | Malformed | FromNative.
Definition which b := match b with
  | Valid | Malformed => Late | MissingName => MissingKey
  | BadLookup => BadItem | FromNative => Standalone end.
Definition input b := match b with Malformed => invalid | _ => encoded end.
Definition response b := match b with Malformed => Raised type_error | _ => outcome (which b) end.
Definition delivered b :=
  let k := which b in
  match b with
  | Malformed => State Missing [Decode]
  | _ => State (final_slot k) ([Decode] ++ trace k ++ [finish k name])
  end.

Theorem bytes_recorded b :
  run_bytes (fixture (which b)) decode (input b) start = (response b,delivered b).
Proof. destruct b; by vm_compute. Qed.

Theorem alias_roots :
  trace Alias =
    [CreateList; ReadBuiltins name; GetItem name; Called (HookArgs name name name fromlist);
     Drop name None; Probe true primary name; Drop primary None;
     Drop name None; Drop name None; Drop name None; Drop fromlist None].
Proof. by vm_compute. Qed.

Theorem late_rebind :
  run_import (fixture Late) name start = (Returned original,final Late) ∧
  value (slot (final Late)) = Some replacement ∧ original ≠ replacement.
Proof. split; [apply recorded|by vm_compute]. Qed.
