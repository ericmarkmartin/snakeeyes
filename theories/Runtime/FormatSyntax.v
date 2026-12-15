From Stdlib Require Import List Bool String ZArith ssreflect.
From SnakeEyes.Runtime Require Import Text Metadata FormatNumber.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* The parser records one token per writer call. Adjacent literal
   bytes are emitted together. A doubled percent is a separate write. *)
Inductive modifier := Standard | Long | LongLong | Size | Difference | Maximum.
Inductive integer := Signed | Unsigned (k : radix).
Inductive display := Repr | Str | Ascii | TypeOf | TypeName.
Inductive encoding := Narrow | Wide.
Inductive directive :=
  | Numeric (size : modifier) (kind : integer)
  | Character | Pointer
  | StringData (kind : encoding)
  | Unicode
  | Alternative (kind : encoding)
  | Display (kind : display).

Record flags := Flags { left : bool; zero : bool; alternate : bool }.
Definition plain := Flags false false false.
Inductive amount := Missing | Fixed (n : Z) | Star.
Inductive token :=
  | Literal (s : text)
  | Percent
  | Conversion (mode : flags) (width precision : amount) (op : directive).

Fixpoint flag_run f (s : text) : flags * text :=
  match s with
  | 45 :: rest => flag_run (Flags true (zero f) (alternate f)) rest
  | 48 :: rest => flag_run (Flags (left f) true (alternate f)) rest
  | 35 :: rest => flag_run (Flags (left f) (zero f) true) rest
  | _ => (f,s)
  end.

Definition decimal (c : Z) := (48 <=? c) && (c <? 58).
Fixpoint digits (n : Z) (s : text) : Z * text :=
  match s with
  | c :: rest => if decimal c then digits (10 * n + c - 48) rest else (n,s)
  | [] => (n,[])
  end.

Definition measure (s : text) :=
  match s with
  | [] => (Missing,[])
  | 42 :: rest => (Star,rest)
  | c :: rest =>
      if decimal c then let '(n,more) := digits (c - 48) rest in (Fixed n,more)
      else (Missing,s)
  end.

Definition size (s : text) :=
  match s with
  | 108 :: 108 :: rest => (LongLong,rest)
  | 108 :: rest => (Long,rest)
  | 122 :: rest => (Size,rest)
  | 116 :: rest => (Difference,rest)
  | 106 :: rest => (Maximum,rest)
  | _ => (Standard,s)
  end.

Definition string_kind m :=
  match m with Standard => Some Narrow | Long => Some Wide | _ => None end.

Definition conversion m width precision (c : Z) :=
  match c with
  | 100 | 105 => Some (Numeric m Signed)
  | 111 => Some (Numeric m (Unsigned Octal))
  | 117 => Some (Numeric m (Unsigned Decimal))
  | 120 => Some (Numeric m (Unsigned LowerHex))
  | 88 => Some (Numeric m (Unsigned UpperHex))
  | 115 => option_map StringData (string_kind m)
  | 86 => option_map Alternative (string_kind m)
  | _ =>
      match m with
      | Standard =>
          match c with
          | 99 | 112 =>
              match width,precision with
              | Missing,Missing => Some (if c =? 99 then Character else Pointer)
              | _,_ => None
              end
          | 85 => Some Unicode
          | 82 => Some (Display Repr)
          | 83 => Some (Display Str)
          | 65 => Some (Display Ascii)
          | 84 => Some (Display TypeOf)
          | 78 => Some (Display TypeName)
          | _ => None
          end
      | _ => None
      end
  end.

Definition field (s : text) : option (token * text) :=
  match s with
  | 37 :: rest => Some (Percent,rest)
  | _ =>
    let '(f,s) := flag_run plain s in
    let '(width,s) := measure s in
    let '(precision,s) := match s with 46 :: r => measure r | _ => (Missing,s) end in
    let '(m,s) := size s in
    match s with
    | [] => None
    | c :: rest => option_map (fun op => (Conversion f width precision op,rest))
                              (conversion m width precision c)
    end
  end.

Fixpoint literal (acc s : text) : option (token * text) :=
  match s with
  | [] | 37 :: _ => Some (Literal (rev acc),s)
  | c :: rest => if (0 <? c) && (c <? 128) then literal (c :: acc) rest else None
  end.

Definition next (s : text) :=
  match s with
  | 37 :: rest => field rest
  | _ => literal [] s
  end.

(* Failure excludes the format from this typed profile. In particular
   it cannot shift the remaining argument list to another C type. *)
Fixpoint scan (fuel : nat) (s : text) : option (list token) :=
  match s,fuel with
  | [],_ => Some []
  | _,O => None
  | _,S n =>
      match next s with
      | Some (t,rest) => option_map (cons t) (scan n rest)
      | None => None
      end
  end.
Definition parse (s : text) := scan (List.length s) s.

Example parse_mixed :
  parse (ascii "%*.*R is %04zd%%") = Some
    [Conversion plain Star Star (Display Repr); Literal (ascii " is ");
     Conversion (Flags false true false) (Fixed 4) Missing (Numeric Size Signed); Percent].
Proof. reflexivity. Qed.

Example parse_kinds :
  parse (ascii "%#T%lV%-05.2llX") = Some
    [Conversion (Flags false false true) Missing Missing (Display TypeOf);
     Conversion plain Missing Missing (Alternative Wide);
     Conversion (Flags true true false) (Fixed 5) (Fixed 2) (Numeric LongLong (Unsigned UpperHex))].
Proof. reflexivity. Qed.

Example invalid_fields :
  parse (ascii "%1c") = None /\ parse (ascii "%0.1p") = None /\
  parse (ascii "%llU") = None /\ parse (ascii "%") = None /\ parse [128] = None.
Proof. repeat split. Qed.
