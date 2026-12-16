From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import Result CacheStatus CacheProfile CacheObservation CacheScene.

Definition reply k : api_result bool nat :=
  match k with
  | Empty | Swap | Remove | Reroute => Returned false
  | StoredNone | NoSpec | NoFlag | SelfTable | AllAlias => Returned true
  | BadFirst | BadSecond => Raised key_error
  | BadSpec => Raised init_error
  | BadFlag => Raised flag_error
  | BadTruth => Raised type_error
  | BadWait => Raised wait_error
  end.

Definition last_slot k :=
  match k with
  | Swap | Reroute => New
  | Remove | BadWait | BadSecond => Missing
  | BadTruth => Brief
  | _ => initial k
  end.

Definition drop x := Release x None.
Definition read := [Read true primary;drop primary].
Definition hit x := read ++ [drop x;drop x].
Definition unwind e := [Release original (Some e); Trim e].
Definition testing := [Spec original;Flag spec_value;Truth flag_value].
Definition tested := testing ++ [drop flag_value;drop spec_value].

(* Every release is listed, including non-final occurrences. The trace
   distinguishes identical result codes with different ownership paths. *)
Definition expected k : list event :=
  match k with
  | Empty => read
  | StoredNone => read ++ [drop none_value]
  | NoSpec => read ++ [Spec original] ++ hit original
  | NoFlag => read ++ [Spec original;Flag spec_value;drop spec_value] ++ hit original
  | SelfTable => read ++ [Spec primary] ++ hit primary
  | AllAlias => read ++ [Spec name;Flag name;Truth name;drop name;drop name;
                        Wait name;drop name] ++ hit name
  | Swap => read ++ tested ++ [Wait name;drop wait_token] ++ read ++
           [drop replacement;drop original]
  | Remove => read ++ tested ++ read ++ [drop original]
  | Reroute => read ++ [Spec original;Read false alternate;drop alternate;
                       drop replacement;drop original]
  | BadFirst => [Read true primary;Release primary (Some key_error)]
  | BadSecond => read ++ [Spec original;Read true primary;Release primary (Some key_error)]
                 ++ unwind key_error
  | BadSpec => read ++ [Spec original] ++ unwind init_error
  | BadFlag => read ++ [Spec original;Flag spec_value;Release spec_value (Some flag_error)]
               ++ unwind flag_error
  | BadTruth => read ++ testing ++ [Release flag_value (Some type_error);
                Release spec_value (Some type_error)] ++ unwind type_error
  | BadWait => read ++ tested ++ [Wait name] ++ unwind wait_error
  end.

Definition final k :=
  Scene k (last_slot k) true (match k with Reroute => true | _ => false end) (expected k).

Theorem recorded k : observation callbacks name (start k) = (reply k,final k).
Proof. destruct k; vm_compute; reflexivity. Qed.

Corollary exact_trace k rs out after :
  status_trace (profile callbacks) name (start k,rs) out after <->
    out = reply k ∧ after = (final k,rs).
Proof. by rewrite observation_exact recorded. Qed.
