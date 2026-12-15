From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward VaList.
Local Open Scope list_scope.

(* A fixed import needs the original promoted C types. Only the
   corresponding load instructions forget the long / long long
   distinction or the referent type of a pointer. *)
Inductive kind :=
  | Pointer (to : pointer_kind)
  | Number (it : int_type)
  | WideNumber (signed : bool).

Definition classify (a : argument) :=
  match a with
  | Ptr to _ => Pointer to
  | Integer it _ => Number it
  | LongLong signed _ => WideNumber signed
  end.

Definition operation k :=
  match k with
  | Pointer _ => PtrOp
  | Number it => IntOp it
  | WideNumber signed => IntOp (if signed then i64 else u64)
  end.

Definition denotes (v : val) (a : argument) :=
  match a with
  | Ptr _ p => v = val_of_loc p
  | Integer it n => val_to_Z v it = Some n
  | LongLong signed n => val_to_Z v (if signed then i64 else u64) = Some n
  end.

Definition parameters names kinds : list parameter :=
  zip names (operation <$> kinds).

Lemma typed v a name : denotes v a -> well_typed v (name,operation (classify a)).
Proof.
  destruct a as [k p|it n|signed n].
  - intros ->. apply pointer_arg.
  - apply integer_arg.
  - apply integer_arg.
Qed.

Lemma all_typed vs args names kinds :
  length names = length kinds -> (classify <$> args) = kinds ->
  Forall2 denotes vs args -> Forall2 well_typed vs (parameters names kinds).
Proof.
  intros Hlen <- H. revert names Hlen. induction H; intros [|name names] Hlen; try done.
  constructor; first by apply typed. apply IHForall2. by injection Hlen.
Qed.

Lemma representable v a : denotes v a -> VaList.representable a.
Proof.
  destruct a as [k p|it n|signed n]; first done.
  all: intros H; eapply val_to_Z_in_range; exact H.
Qed.

Lemma long_distinct n :
  classify (LongLong true n) ≠ classify (Integer i64 n) /\
  operation (classify (LongLong true n)) = operation (classify (Integer i64 n)).
Proof. split; done. Qed.
