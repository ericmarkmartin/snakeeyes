From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FormatSyntax FormatFields.
From SnakeEyes.CAPI Require Import FormatArgs FormatReader.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

(* Variadic types are checked at the import. Here, the two integer
   representations have the same value semantics. A %V operand is
   selected using the first pointer after consuming both arguments. *)
Definition arg := operand loc loc loc.
Definition instruction := FormatFields.piece loc loc loc.
Definition choose k p fallback : arg :=
  if decide (p = NULL_loc) then Data k fallback else TextObject p.

Definition operand_of (op : directive) (vs : list VaList.argument) : option arg :=
  match op,vs with
  | Numeric size kind,[VaList.Integer _ n]
  | Numeric size kind,[VaList.LongLong _ n] => Some (Number size kind n)
  | Character,[VaList.Integer _ n] => Some (Point n)
  | Pointer,[VaList.Ptr _ p] => Some (Address p)
  | StringData k,[VaList.Ptr _ p] => Some (Data k p)
  | Unicode,[VaList.Ptr _ p] => Some (TextObject p)
  | Display k,[VaList.Ptr _ p] => Some (Show k p)
  | Alternative k,[VaList.Ptr _ p; VaList.Ptr _ s] => Some (choose k p s)
  | _,_ => None
  end.

Definition amount_of (n : amount) (vs : list VaList.argument) :=
  match n,vs with
  | Missing,_ => Some (Default,vs)
  | Fixed z,_ => Some (Constant z,vs)
  | Star,VaList.Integer _ z :: rest => Some (Supplied z,rest)
  | Star,_ => None
  end.

Definition unpack (t : chunk) : option instruction :=
  match t.1 with
  | Literal s => Some (Copy s)
  | Percent => Some Escape
  | Conversion mode w p op =>
      amount_of w t.2 ≫= λ a,
      amount_of p a.2 ≫= λ b,
      Field (Layout mode a.1 b.1) <$> operand_of op b.2
  end.

Lemma amount_args b vs :
  amount_of (describe b) (bound_args b ++ vs) = Some (b,vs).
Proof. by destruct b. Qed.

Section Project.
  Context {O : Type}.
  Local Notation actual := (operand (loc * O) (loc * text) loc).
  Definition compact (a : actual) :=
    match a with
    | Choice k obj fallback => choose k (nullable obj) (nullable fallback)
    | _ => project_arg fst fst id a
    end.
  Definition select (p : piece O) : instruction :=
    match p with
    | Field f a => Field f (compact a)
    | Copy s => Copy s
    | Escape => Escape
    end.

  Lemma operand_args (a : actual) :
    operand_of (code a) (values a) = Some (compact a).
  Proof.
    destruct a as [m k n| | | | | |]; try done. by destruct m,k.
  Qed.

  Theorem unpack_plan (p : piece O) : unpack (erase p) = Some (select p).
  Proof.
    destruct p as [s| |[f w prec] a]; try done.
    rewrite /unpack /erase /= amount_args /= amount_args /= operand_args //.
  Qed.

  Corollary unpack_all x : mapM unpack (plan (O:=O) x) = Some (select <$> x.2).
  Proof.
    rewrite /plan. induction x.2 as [|p ps IH]; first done.
    by rewrite /= unpack_plan IH.
  Qed.
End Project.
