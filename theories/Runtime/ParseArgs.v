From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed.

(* Fixed O units. Keyword-only units are optional in this profile.
   A colon suffix names the function. A semicolon supplies its message. *)
Record pattern := Pattern {
  required : nat;
  optional : nat;
  keyword_only : nat
}.
Definition positional p := (required p + optional p)%nat.
Definition arity p := (positional p + keyword_only p)%nat.
Definition format p : text :=
  repeat 79%Z (required p) ++
  (if Nat.eqb (optional p + keyword_only p) 0 then [] else [124%Z]) ++
  repeat 79%Z (optional p) ++
  (if Nat.eqb (keyword_only p) 0 then [] else [36%Z]) ++
  repeat 79%Z (keyword_only p).
Definition matches_body (body bytes : text) :=
  bytes = body \/ exists suffix, bytes = body ++ (58%Z :: suffix) \/
                                 bytes = body ++ (59%Z :: suffix).
Definition matches p := matches_body (format p).

Inductive convention := SingleInput | TupleInput.
Inductive problem :=
| NeedTuple | NeedDictionary | WrongCount | OldStyle | MissingArgument
| DuplicateArgument | UnknownKeyword | NonStringKey | LookupFailure.

Record parser (W O E : Type) := Parser {
  arrays : array_model W O E;
  raise : problem -> W -> E -> W -> Prop
}.
Arguments Parser {W O E} _ _.
Arguments arrays {W O E} _.
Arguments raise {W O E} _.

(* A slot may be skipped, or the parser may stop before reaching it.
   Even a failed parse may have written some earlier outputs. *)
Record report (O E : Type) := Report {
  writes : list (option O);
  status : api_result unit E
}.
Arguments Report {O E} _ _.
Arguments writes {O E} _.
Arguments status {O E} _.

Definition accepted {O E} (items : list O) : report O E := Report (Some <$> items) (Returned tt).
Definition rejected {O E} (e : E) : report O E := Report [] (Raised e).

Section Parse.
  Context {W O E : Type}.
  Variable m : parser W O E.
  Local Notation tuple := (contents (arrays m) TuplePayload).

  Definition complete (r : report O problem) w (out : report O E) after :=
    writes out = writes r /\
    match status r with
    | Returned tt => status out = Returned tt /\ after = w
    | Raised why => reject (raise m why) w (status out) after
    end.

  Definition unpack min max w t : report O problem :=
    match tuple w t with
    | None => rejected NeedTuple
    | Some xs => if (min <=? length xs)%nat && (length xs <=? max)%nat
                 then accepted xs else rejected WrongCount
    end.

  Definition single p (arg : option O) : report O problem :=
    match required p, arity p, arg with
    | 0, 0, None => accepted []
    | 0, 0, Some _ | 1, 1, None => rejected WrongCount
    | 1, 1, Some x => accepted [x]
    | _, _, _ => rejected OldStyle
    end.

  Definition decide how p arg w :=
    match how, arg with
    | SingleInput, _ => single p arg
    | TupleInput, Some t => unpack (required p) (arity p) w t
    | TupleInput, None => rejected NeedTuple
    end.

  (* The count proof avoids the separately allocated cleanup array
     used with more than eight format units. *)
  Definition valid how p bytes (arg : option O) :=
    matches p bytes /\ keyword_only p = 0 /\ arity p <= 8 /\
    (how = TupleInput -> is_Some arg).

  Definition parse how p arg w := complete (decide how p arg w) w.
  Definition unpack_tuple min max t w := complete (unpack min max w t) w.

  Lemma complete_accepted xs w out after :
    complete (accepted xs) w out after <-> out = accepted xs /\ after = w.
  Proof.
    destruct out as [ws s]. rewrite /complete /accepted /=.
    split; [intros [-> [-> ->]]|intros [[= -> ->] ->]]; done.
  Qed.

  Lemma complete_rejected why w out after :
    complete (rejected why) w out after <->
    exists e, out = rejected e /\ raise m why w e after.
  Proof.
    destruct out as [ws s]. rewrite /complete /rejected /reject /=.
    split.
    - intros [-> [e [-> Hraise]]]. by exists e.
    - intros [e [[= -> ->] Hraise]]. split; first done. by exists e.
  Qed.

  Lemma tuple_equiv p t w :
    parse TupleInput p (Some t) w = unpack_tuple (required p) (arity p) t w.
  Proof. done. Qed.

  Lemma unpack_success min max t w out after :
    unpack_tuple min max t w out after -> status out = Returned tt ->
    exists xs, tuple w t = Some xs /\ min <= length xs <= max /\
               out = accepted xs /\ after = w.
  Proof.
    rewrite /unpack_tuple /unpack. destruct (tuple w t) as [xs|] eqn:Hxs.
    - destruct ((_ <=? _)%nat && (_ <=? _)%nat) eqn:Hfits.
      + rewrite complete_accepted. intros [-> ->] _. exists xs.
        rewrite andb_true_iff !Nat.leb_le in Hfits. done.
      + rewrite complete_rejected. by intros [e [-> _]].
    - rewrite complete_rejected. by intros [e [-> _]].
  Qed.

  Lemma positional_failure how p arg w out after e :
    parse how p arg w out after -> status out = Raised e ->
    writes out = [] /\ exists why, raise m why w e after.
  Proof.
    have Hshape : (exists xs, decide how p arg w = accepted xs) \/
                  (exists why, decide how p arg w = rejected why).
    { rewrite /decide. destruct how.
      - rewrite /single. destruct (required p) as [|[|r]], (arity p) as [|[|a]], arg;
          first [by left; eexists|by right; eexists].
      - destruct arg as [t|]; last by right; eexists.
        rewrite /unpack. destruct (tuple w t); last by right; eexists.
        destruct (_ && _)%bool; [by left; eexists|by right; eexists]. }
    rewrite /parse. destruct Hshape as [[xs ->]|[why ->]].
    - rewrite complete_accepted. by intros [-> _].
    - rewrite complete_rejected. intros [err [-> Hraise]] [= <-]. split; first done. by eexists.
  Qed.

  Lemma single_identity x w out after :
    parse SingleInput (Pattern 1 0 0) (Some x) w out after <->
    out = accepted [x] /\ after = w.
  Proof. apply complete_accepted. Qed.

  Lemma one_tuple t x w out after :
    tuple w t = Some [x] ->
    parse TupleInput (Pattern 1 0 0) (Some t) w out after <->
    out = accepted [x] /\ after = w.
  Proof. intros Ht. rewrite /parse /decide /unpack Ht. apply complete_accepted. Qed.

  Lemma optional_untouched t x w out after :
    tuple w t = Some [x] ->
    parse TupleInput (Pattern 1 1 0) (Some t) w out after ->
    writes out = [Some x] /\ status out = Returned tt /\ after = w.
  Proof.
    intros Ht. rewrite /parse /decide /unpack Ht /= complete_accepted. by intros [-> ->].
  Qed.
End Parse.
