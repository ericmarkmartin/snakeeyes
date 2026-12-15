From Stdlib Require Import String List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Text Metadata AsciiConversion LongLiteral.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* The short-float backend in Python/dtoa.c accepts no leading spaces
   or underscores. An incomplete exponent is left entirely unconsumed. *)
Definition decimal_digit c := (48 <=? c) && (c <=? 57).

Definition split_digits (s : text) :=
  let tail := trim decimal_digit s in
  (firstn (length s - length tail) s, tail).

Definition exponent_suffix (suffix : text) :=
  match suffix with
  | 69 :: rest | 101 :: rest =>
      let '(_, unsigned) := split_sign rest in
      match unsigned with
      | c :: _ => if decimal_digit c then trim decimal_digit unsigned else suffix
      | [] => suffix
      end
  | _ => suffix
  end.

Definition decimal_suffix (body : text) :=
  let '(whole, rest) := split_digits body in
  let '(fraction, suffix) :=
    match rest with
    | 46 :: more => split_digits more
    | _ => ([],rest)
    end in
  let digits := whole ++ fraction in
  match digits with
  | [] => None
  | _ =>
      if (character_count (trim (Z.eqb 48) digits) <=? 1000000000) &&
         (character_count fraction <=? 1000000000)
      then Some (exponent_suffix suffix) else None
  end.

Fixpoint skip_word (word input : text) : option text :=
  match word, input with
  | [], _ => Some input
  | a :: rest, c :: tail => if lower c =? a then skip_word rest tail else None
  | _, _ => None
  end.

Inductive token := Invalid | Decimal | Inf (negative : bool) | NaN (negative : bool).
Record scan := Scan { form : token; consumed : nat }.

Definition scan_suffix s :=
  let '(negative, body) := split_sign s in
  match decimal_suffix body with
  | Some tail => (Decimal, tail)
  | None =>
      match skip_word (ascii "inf") body with
      | Some tail => (Inf negative,
          match skip_word (ascii "inity") tail with Some rest => rest | None => tail end)
      | None =>
          match skip_word (ascii "nan") body with
          | Some tail => (NaN negative, tail)
          | None => (Invalid, s)
          end
      end
  end.

Definition scan_input s :=
  let '(kind, tail) := scan_suffix s in
  Scan kind (length s - length tail).

Lemma consumed_bound s : (consumed (scan_input s) <= length s)%nat.
Proof. unfold scan_input. destruct (scan_suffix s). simpl. lia. Qed.

Lemma invalid_start s : form (scan_input s) = Invalid -> consumed (scan_input s) = 0%nat.
Proof.
  unfold scan_input, scan_suffix.
  destruct (split_sign s) as [negative body].
  destruct (decimal_suffix body); [discriminate|].
  destruct (skip_word (ascii "inf") body); [discriminate|].
  destruct (skip_word (ascii "nan") body); [discriminate|]. simpl. lia.
Qed.

Example leading_space : scan_input (ascii " 2") = Scan Invalid 0.
Proof. reflexivity. Qed.
Example no_underscores : scan_input (ascii "1_000") = Scan Decimal 1.
Proof. reflexivity. Qed.
Example fraction : scan_input (ascii "+.25E-2!") = Scan Decimal 7.
Proof. reflexivity. Qed.
Example incomplete : scan_input (ascii "-1.e+") = Scan Decimal 3.
Proof. reflexivity. Qed.
Example special_prefix : scan_input (ascii "-INFiniTy!") = Scan (Inf true) 9.
Proof. reflexivity. Qed.
Example partial_word : scan_input (ascii "iNfinite") = Scan (Inf false) 3.
Proof. reflexivity. Qed.
Example payload : scan_input (ascii "+nAn(1)") = Scan (NaN false) 4.
Proof. reflexivity. Qed.

(* The binding supplies a C char and two ints. Restrict the caller to
   ASCII, supported flags and a range avoiding all precision arithmetic
   overflow in the decimal backend. Invalid format codes and nonzero
   repr precision are handled explicitly. *)
Record request := Request { code : Z; precision : Z; flags : Z }.
Definition supported r :=
  0 <= code r < 128 /\ 0 <= precision r <= 1000000 /\ 0 <= flags r < 16.

Inductive mode := Exponent | Fixed | General | Shortest.
Inductive rounding := Short | Significant (n : Z) | AfterPoint (n : Z).
Record options := Options {
  style : mode;
  upper : bool;
  places : Z;
  sign : bool;
  add_dot : bool;
  alternate : bool;
  no_neg_zero : bool
}.

Definition normalize r :=
  let n := precision r in
  let c := code r in
  let opt style count := Some (Options style ((65 <=? c) && (c <=? 90)) count
    (Z.testbit (flags r) 0) (Z.testbit (flags r) 1)
    (Z.testbit (flags r) 2) (Z.testbit (flags r) 3)) in
  match c with
  | 69 | 101 => opt Exponent (n+1)
  | 70 | 102 => opt Fixed n
  | 71 | 103 => opt General (if n =? 0 then 1 else n)
  | 114 => if n =? 0 then opt Shortest 0 else None
  | _ => None
  end.

Definition round_mode opts :=
  match style opts with
  | Shortest => Short
  | Fixed => AfterPoint (places opts)
  | _ => Significant (places opts)
  end.

Inductive classification := Finite | Infinity (negative : bool) | NotANumber (negative : bool).
Definition type_number cls :=
  match cls with Finite => 0 | Infinity _ => 1 | NotANumber _ => 2 end.

(* The result of the opaque dtoa operation has a sign, a string of
   decimal digits without a separator, and a decimal point position. *)
Record digits := Digits { negative : bool; figures : text; point : Z }.

Definition use_exponent opts decpt :=
  match style opts with
  | Exponent => true
  | Fixed => false
  | General =>
      (decpt <=? -4) || ((if add_dot opts then places opts - 1 else places opts) <? decpt)
  | Shortest => (decpt <=? -4) || (16 <? decpt)
  end.

Definition last_digit opts ds :=
  match style opts with
  | Exponent => places opts
  | Fixed => point ds + places opts
  | General => if alternate opts then places opts else character_count (figures ds)
  | Shortest => character_count (figures ds)
  end.

Definition valid_digits opts ds :=
  Forall (fun c => decimal_digit c = true) (figures ds) /\
  -323 <= point ds <= 309 /\
  character_count (figures ds) <= Z.max 0 (last_digit opts ds).

Definition prefix (opts : options) (neg : bool) : text :=
  if neg then [45] else if sign opts then [43] else [].

Definition zero ds :=
  match figures ds with [] | [48] => true | _ => false end.

Definition exponent (caps : bool) n :=
  let k := Z.abs n in
  [if caps then 69 else 101; if n <? 0 then 45 else 43] ++
  (if 100 <=? k then [48 + k / 100] else []) ++
  [48 + k / 10 mod 10; 48 + k mod 10].

Definition finite opts ds :=
  let exp := use_exponent opts (point ds) in
  let decpt := if exp then 1 else point ds in
  let left := Z.min 0 (decpt - 1) in
  let right := Z.max (last_digit opts ds)
    (if negb exp && add_dot opts then decpt + 1 else decpt) in
  let padded := repeat 48 (Z.to_nat (-left)) ++ figures ds ++
    repeat 48 (Z.to_nat (right - character_count (figures ds))) in
  let whole := firstn (Z.to_nat (decpt - left)) padded in
  let frac := skipn (Z.to_nat (decpt - left)) padded in
  prefix opts (negative ds && negb (no_neg_zero opts && zero ds)) ++ whole ++
    (match frac with [] => if alternate opts then [46] else [] | _ => 46 :: frac end) ++
    (if exp then exponent (upper opts) (point ds - 1) else []).

Definition render opts cls ds :=
  match cls with
  | Finite => finite opts ds
  | Infinity neg => prefix opts neg ++ (if upper opts then ascii "INF" else ascii "inf")
  | NotANumber _ => prefix opts false ++ (if upper opts then ascii "NAN" else ascii "nan")
  end.

Definition shortest := Request 114 0 0.
Example shortest_normalize : normalize shortest =
  Some (Options Shortest false 0 false false false false).
Proof. reflexivity. Qed.
Example padded : finite (Options Fixed false 4 true false false false)
  (Digits false [50;53] 0) = ascii "+0.2500".
Proof. reflexivity. Qed.
Example rounded_negative_zero : finite (Options Fixed false 2 false false false true)
  (Digits true [] (-2)) = ascii "0.00".
Proof. reflexivity. Qed.
Example large : finite (Options Shortest false 0 false false false false)
  (Digits true [49;50] 309) = ascii "-1.2e+308".
Proof. reflexivity. Qed.
Example capped : finite (Options Exponent true 3 true false false false)
  (Digits false [55] 1) = ascii "+7.00E+00".
Proof. reflexivity. Qed.
Example dots : finite (Options Shortest false 0 false true false false)
  (Digits false [49;50] 3) = ascii "120.0".
Proof. reflexivity. Qed.
Example nan_sign : render (Options General true 4 true false false false)
  (NotANumber true) (Digits true [] 0) = ascii "+NAN".
Proof. reflexivity. Qed.
