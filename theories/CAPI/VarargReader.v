From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import CString BuildInput.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.Vararg.

(* Recover an argument using the promoted C type in the fixed import.
   Equal machine representations do not erase different variadic types. *)
Definition unpack (k : Vararg.kind) (v : val) :=
  match k with
  | Vararg.Pointer to => VaList.Ptr to <$> val_to_loc v
  | Vararg.Number it => VaList.Integer it <$> val_to_Z v it
  | Vararg.WideNumber sign => VaList.LongLong sign <$> val_to_Z v (if sign then i64 else u64)
  end.

Fixpoint unpack_all (ks : list Vararg.kind) (vs : list val) :=
  match ks,vs with
  | [],[] => Some []
  | k::ks,v::vs =>
      match unpack k v,unpack_all ks vs with
      | Some a,Some rest => Some (a::rest)
      | _,_ => None
      end
  | _,_ => None
  end.

Lemma unpack_one v a :
  Vararg.denotes v a -> unpack (Vararg.classify a) v = Some a.
Proof.
  destruct a as [k p|it n|sign n]; simpl.
  - intros ->. by rewrite val_to_of_loc.
  - by intros ->.
  - by intros ->.
Qed.

Lemma unpack_stream kinds vs ds :
  Vararg.classify <$> ds = kinds -> Forall2 Vararg.denotes vs ds ->
  unpack_all kinds vs = Some ds.
Proof.
  intros <- H. induction H; first done. by rewrite /= (unpack_one _ _ H) IHForall2.
Qed.

Section Source.
  Context `{!refinedcG Σ}.
  Definition bytes (f : format_arg) := cstring_fraction f.1 f.2.
  Definition stream kinds vs ds : iProp Σ :=
    ⌜Vararg.classify <$> ds = kinds ∧ Forall2 Vararg.denotes vs ds⌝%I.
End Source.
