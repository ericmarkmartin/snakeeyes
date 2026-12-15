From Stdlib Require Import List ZArith Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Text Metadata StringFormat FormatNumber FormatSyntax.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* A literal bound belongs to the format string. A supplied one costs
   a promoted integer in the argument stream. *)
Inductive bound := Default | Constant (n : Z) | Supplied (n : Z).
Definition describe b :=
  match b with Default => Missing | Constant n => Fixed n | Supplied _ => Star end.
Definition value b := match b with Default => -1 | Constant n | Supplied n => n end.
Definition safe top b :=
  match b with
  | Default => True
  | Constant n => 0 <= n <= top
  | Supplied n => -(2^31) <= n < 2^31
  end.

Record layout := Layout {
  options : flags;
  width : bound;
  precision : bound
}.
Definition ordinary := Layout plain Default Default.
Definition limit f := value (precision f).
Definition minimum f :=
  match width f with Supplied n => Z.abs n | b => value b end.
Definition align_left f :=
  left (options f) || match width f with Supplied n => n <? 0 | _ => false end.

(* CPython records a negative precision from '*' as -2. Restrict
   dynamic precision to nonnegative counts. The upper bound for
   signed integer precision also reserves space for a minus sign. *)
Definition valid top f op :=
  safe top (width f) /\ safe top (precision f) /\
  (match precision f with Supplied n => 0 <= n | _ => True end) /\
  (match op with Numeric _ Signed => limit f < top | _ => True end).

Definition clip f (s : text) :=
  if limit f <? 0 then s else firstn (Z.to_nat (limit f)) s.
Definition pad f := FormatNumber.pad (align_left f) (minimum f).
Definition string f s := pad f (clip f s).
Definition narrow f s := pad f (replace_utf8 (clip f s)).
Definition number f kind n :=
  FormatNumber.number (match kind with Signed => Decimal | Unsigned k => k end)
    (align_left f) (zero (options f)) (minimum f) (limit f) n.

Inductive operand (O S P : Type) :=
  | Number (size : modifier) (kind : integer) (n : Z)
  | Point (n : Z)
  | Address (ptr : P)
  | Data (kind : encoding) (s : S)
  | TextObject (obj : O)
  | Choice (kind : encoding) (obj : option O) (fallback : option S)
  | Show (kind : display) (obj : O).
Arguments Number {O S P} _ _ _.
Arguments Point {O S P} _.
Arguments Address {O S P} _.
Arguments Data {O S P} _ _.
Arguments TextObject {O S P} _.
Arguments Choice {O S P} _ _ _.
Arguments Show {O S P} _ _.
Inductive piece (O S P : Type) :=
  | Copy (s : text)
  | Escape
  | Field (f : layout) (arg : operand O S P).
Arguments Copy {O S P} _.
Arguments Escape {O S P}.
Arguments Field {O S P} _ _.

Section Fields.
  Context {O S P O' S' P' : Type}.
  Definition code (arg : operand O S P) :=
    match arg with
    | Number m k _ => Numeric m k
    | Point _ => Character
    | Address _ => Pointer
    | Data k _ => StringData k
    | TextObject _ => Unicode
    | Choice k _ _ => Alternative k
    | Show k _ => Display k
    end.
  Definition shape (p : piece O S P) :=
    match p with
    | Copy s => Literal s
    | Escape => Percent
    | Field f a => Conversion (options f) (describe (width f)) (describe (precision f)) (code a)
    end.

  Definition safe_piece top (p : piece O S P) :=
    match p with
    | Field f a => valid top f (code a) /\
        match a with Choice _ None None => False | _ => True end
    | _ => True
    end.

  Definition accepts top s (ps : list (piece O S P)) :=
    parse s = Some (map shape ps) /\ Forall (safe_piece top) ps.

  Variable obj : O -> O'.
  Variable data : S -> S'.
  Variable ptr : P -> P'.
  Definition project_arg (a : operand O S P) : operand O' S' P' :=
    match a with
    | Number m k n => Number m k n
    | Point n => Point n
    | Address p => Address (ptr p)
    | Data k s => Data k (data s)
    | TextObject x => TextObject (obj x)
    | Choice k x s => Choice k (option_map obj x) (option_map data s)
    | Show k x => Show k (obj x)
    end.

  Definition project (p : piece O S P) : piece O' S' P' :=
    match p with
    | Copy s => Copy s
    | Escape => Escape
    | Field f a => Field f (project_arg a)
    end.
End Fields.

Lemma shape_project {O S P O' S' P'} (obj : O -> O') (data : S -> S') (ptr : P -> P')
    (p : piece O S P) :
  shape (project obj data ptr p) = shape p.
Proof. by destruct p as [| |f []]. Qed.

Example unicode_vs_bytes :
  let f := Layout plain (Supplied (-3)) (Supplied 1) in
  string f [233;65] = [233;32;32] /\ narrow f [195;169;65] = [65533;32;32].
Proof. split; reflexivity. Qed.

Example zero_padding :
  number (Layout (Flags false true false) (Constant 6) (Constant 2)) Signed (-17) =
  [45;48;48;48;49;55].
Proof. reflexivity. Qed.
