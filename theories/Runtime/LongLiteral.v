From Stdlib Require Import List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Text AsciiConversion.
Import ListNotations.
Local Open Scope Z_scope.

(* CPython validates the whole string before converting the digits.
   Keep the exact spelling between the prefix and trailing whitespace
   because a large decimal can be passed to _pylong.int_from_string. *)
Record literal := Literal {
  negative : bool;
  base : Z;
  reject_nonzero : bool;
  spelling : text
}.

Inductive validation := Valid (raw : text) | Invalid (remaining : nat).
Inductive syntax := BadBase | BadLiteral (offset : nat) | Parsed (value : literal).

Definition prepend c result :=
  match result with
  | Valid raw => Valid (c :: raw)
  | Invalid rem => Invalid rem
  end.

Definition starts_digit radix (s : text) :=
  match s with [] => false | c :: _ => digit c <? radix end.

Fixpoint scan radix (s : text) :=
  match s with
  | [] => Valid []
  | c :: rest =>
      if digit c <? radix then prepend c (scan radix rest)
      else if c =? 95 then
        if starts_digit radix rest then prepend c (scan radix rest)
        else Invalid (length s)
      else match trim space s with
           | [] => Valid []
           | trailing => Invalid (length trailing)
           end
  end.

Definition validate radix body :=
  if starts_digit radix body then scan radix body else Invalid (length body).

Definition split_sign (s : text) :=
  match s with
  | 43 :: rest => (false, rest)
  | 45 :: rest => (true, rest)
  | _ => (false, s)
  end.

Definition prefix (s : text) :=
  match s with 48 :: c :: _ => prefix_base c | _ => 0 end.

Definition strip_prefix (s : text) :=
  match skipn 2 s with 95 :: rest => rest | other => other end.

Definition parse radix input :=
  if (radix =? 0) || ((2 <=? radix) && (radix <=? 36)) then
    let '(neg, body) := split_sign (trim space input) in
    let pref := prefix body in
    let auto := radix =? 0 in
    let has_prefix := (0 <? pref) && (auto || (radix =? pref)) in
    let actual := if has_prefix then pref else if auto then 10 else radix in
    let legacy := auto && negb has_prefix && (hd 0 body =? 48) in
    let rest := if has_prefix then strip_prefix body else body in
    match validate actual rest with
    | Invalid rem => BadLiteral (length input - rem)
    | Valid raw => Parsed (Literal neg actual legacy raw)
    end
  else BadBase.

Definition figures lit := filter (fun c => negb (c =? 95)) (spelling lit).
Definition count lit := Z.of_nat (length (figures lit)).
Definition magnitude lit :=
  fold_left (fun acc c => base lit * acc + digit c) (figures lit) 0.
Definition signed lit n := if negative lit then -n else n.
Definition rejects lit n := reject_nonzero lit && negb (n =? 0).
Definition binary radix :=
  match radix with 2 | 4 | 8 | 16 | 32 => true | _ => false end.

(* Zero disables the configured limit. Powers of two bypass it. *)
Definition exceeds threshold maximum lit :=
  negb (binary (base lit)) && (threshold <? count lit) &&
  (0 <? maximum) && (maximum <? count lit).

Definition uses_helper enabled lit :=
  enabled && (base lit =? 10) && (6000 <? count lit).

Lemma syntax_offset radix input pos :
  parse radix input = BadLiteral pos -> (pos <= length input)%nat.
Proof.
  unfold parse. destruct (_ || _); [|discriminate]. destruct (split_sign _).
  destruct (validate _ _); [discriminate|]. intros H. injection H as <-. lia.
Qed.

Lemma power_of_two_unlimited threshold maximum lit :
  binary (base lit) = true -> exceeds threshold maximum lit = false.
Proof. intros H. unfold exceeds. rewrite H. reflexivity. Qed.

Lemma limit_disabled threshold lit : exceeds threshold 0 lit = false.
Proof. unfold exceeds. rewrite andb_false_r. reflexivity. Qed.

Definition evaluate radix input :=
  match parse radix input with
  | Parsed lit => if rejects lit (magnitude lit) then None else Some (signed lit (magnitude lit))
  | _ => None
  end.

Example prefix_underscore : evaluate 0 [32;45;48;88;95;65;95;102;32] = Some (-175).
Proof. reflexivity. Qed.
Example legacy_number : evaluate 0 [48;95;49] = None.
Proof. reflexivity. Qed.
Example legacy_zero : evaluate 0 [48;95;48] = Some 0.
Proof. reflexivity. Qed.
Example misplaced_sign : parse 10 [32;45;32;50] = BadLiteral 2.
Proof. reflexivity. Qed.
Example doubled_separator : parse 10 [49;95;95;50] = BadLiteral 1.
Proof. reflexivity. Qed.
Example digits_after_space : parse 10 [49;32;32;50] = BadLiteral 3.
Proof. reflexivity. Qed.
Example invalid_radix : parse 37 [49] = BadBase.
Proof. reflexivity. Qed.
