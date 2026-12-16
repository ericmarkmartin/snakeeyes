From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ParseArgs ParseUnits PathConversion
  PathGraph PathCodec PathCases PathTuple.

(* One generated triple converter can receive one, two or three
   values. The extra scenarios fail preflight. No converter is
   entered when the required argument count is not met. *)
Inductive scenario := Short | Double | Rollback | TooFew | NonTuple.
Definition input s :=
  match s with
  | Short | TooFew => single_args
  | Double => pair_args
  | Rollback => triple_args
  | NonTuple => receiver
  end.
Definition limit s := match s with Short => 1%nat | _ => 2%nat end.
Definition directions := [BytesPath;TextPath;TextPath].
Definition format s := ParseUnits.body units (limit s) directions.
Lemma valid_format s : valid units (limit s) directions (format s).
Proof. split; [by destruct s; simpl; lia|by left]. Qed.

Definition good s y : ParseUnits.answer nat nat :=
  match s with
  | Short => Answer [Stored y;Unchanged;Unchanged] (Returned tt)
  | Double => Answer [Stored y;Stored new_text;Unchanged] (Returned tt)
  | _ => Answer [Disposed y;Disposed new_text;Refused] (Raised value_error)
  end.

Definition result s k :=
  match s with
  | TooFew => before_first 3 type_error
  | NonTuple => before_first 3 system_error
  | _ => match PathCases.output BytesPath k with
    | Returned y => good s y
    | Raised e => Answer [Refused;Unchanged;Unchanged] (Raised e)
    end
  end.

(* The third argument is a direct string with a zero. It raises
   before registration, then the parser unwinds the two successful
   conversions from left to right with the exception still pending. *)
Definition refused w :=
  free nul_text (Some value_error) (emit w (Report (EmbeddedNUL TextPath) None)).
Definition rolled y w :=
  free new_text (Some value_error) (free y (Some value_error) (refused w)).
Definition final s k :=
  let first := PathCases.finished BytesPath k in
  match s with
  | TooFew | NonTuple => start k
  | _ => match PathCases.output BytesPath k with
    | Raised _ => first
    | Returned y =>
        match s with
        | Short => first
        | Double => next first
        | _ => rolled y (next first)
        end
    end
  end.

Theorem exact_result s k r after :
  parse units (limit s) directions (input s) (start k) r after <->
  r = result s k /\ after = final s k.
Proof.
  have H : worker (limit s) directions (input s) (start k) = (result s k, final s k).
  { by destruct s,k; vm_compute. }
  by rewrite worker_ok H.
Qed.

Theorem mutation_survives :
  EffectTrace.effect_at (PathConversion.resolve model receiver)
    (final Rollback StringResult) (Returned new_text) (next (final Rollback StringResult)) /\
  swapped (final Rollback StringResult) = true.
Proof. split; [apply next_call|]; done. Qed.
