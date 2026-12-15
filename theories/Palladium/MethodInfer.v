From Stdlib Require Import Bool ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed Result.
From SnakeEyes.Palladium Require Import Language Sequences SlotProgram MethodEffect
  Analysis Infer Named.

Definition scalar_report limit (z : Z) :=
  if Z.ltb z 0 then only_error else count_result limit (Z.to_nat z).

Lemma scalar_report_sound {Id} limit (fault : Id) z :
  admits fault (scalar_report limit z) (length_result (convert_scalar limit fault (Returned z))).
Proof.
  rewrite /scalar_report /convert_scalar.
  destruct (Z.ltb z 0); [done|apply count_sound].
Qed.

Definition method_report limit f answer :=
  if always_aborts f then only_error else add_error (may_raise f) (scalar_report limit answer).

Section Checker.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.
  Variable implementations : length_slot -> option (hook * Z).

  (* A missing fact cannot be treated as a missing method. An
     untracked class could select a body that changes the payload or
     requires a different kind of receiver. *)
  Definition method_effect info :=
    match known_slot info with
    | None => None
    | Some k =>
        match implementations k with
        | Some (f,answer) =>
            if allowed family f then Some (f,method_report limit f answer) else None
        | None => Some (Keep,measure limit info)
        end
    end.

  (* Scalar-only clients need only post-call facts. An object client
     also uses the hook to update aliases in the published row. *)
  Definition method_read info :=
    (λ '(f,r), (update_facts mode f info,r)) <$> method_effect info.

  Definition inspect_methods {Name} `{EqDecision Name} :=
    named_with (Name := Name) mode family method_read.

  Definition check_methods {Name} `{EqDecision Name} (x : Name) info body expected :=
    match inspect_methods x info body with
    | Some r => proves_value r expected
    | None => false
    end.
End Checker.
