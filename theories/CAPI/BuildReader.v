From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildSequence BuildPlan BuildUnits BuildRead.
From SnakeEyes.Iris Require Import Contract Bind BuildDrain BuildGroup BuildMap BuildCall BuildReader.
From SnakeEyes.CAPI Require Import CString BuildInput BuildCall BuildPlan BuildLink.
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

Lemma legal {Σ W O E} (a : input Σ W O E) :
  BuildRead.shape (spelling a) (physical a).
Proof.
  destruct a as [t p x|form n|p [k [n|] s]|t p d b back].
  - destruct t; apply single; done.
  - destruct form; apply single; done.
  - destruct k; apply double; done.
  - destruct k; apply single; done.
  - destruct t; apply double; done.
Qed.

(* Every valid description of the same physical call gives the same
   dispatch tree, even if it describes a different callback contract. *)
Theorem recover {Σ W O E} (p : plan (input Σ W O E)) kinds vs :
  shape p = kinds -> Forall2 Vararg.denotes vs (args p) ->
  (unpack_all kinds vs ≫= decode (render spelling p)) = Some (transform erase p).
Proof.
  intros Hk Hv. rewrite (unpack_stream _ _ _ Hk Hv).
  exact (decode_plan spelling physical legal p).
Qed.

Corollary dispatch_determined {Σ W O E} (p q : plan (input Σ W O E)) kinds vs :
  render spelling p = render spelling q -> shape p = kinds -> shape q = kinds ->
  Forall2 Vararg.denotes vs (args p) -> Forall2 Vararg.denotes vs (args q) ->
  transform erase p = transform erase q.
Proof.
  intros He Hp Hq Hvp Hvq. have H := recover p kinds vs Hp Hvp.
  rewrite He (recover q kinds vs Hq Hvq) in H. by injection H.
Qed.

Section Link.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> BuildSequence.cursor O -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E (BuildSequence.cursor O).
  Variable dict : dict_entries Σ O E.
  Local Notation result := (api_result O E).
  Variable singleton : program Σ result.
  Variable to_value : binding Σ result val.
  Variable convert : token -> program Σ result.
  Local Notation all := (obligations m runtime receiver owned hold raised private
    svc seq dict singleton to_value convert).
  Local Notation realize := (realizes svc seq dict singleton to_value convert).

  Definition bytes (f : format_arg) := cstring_fraction f.1 f.2.
  Definition stream kinds vs ds : iProp Σ :=
    ⌜Vararg.classify <$> ds = kinds ∧ Forall2 Vararg.denotes vs ds⌝%I.
  Definition bounded s := character_count s ≤ max_int i32.
  Definition direct kinds := reader bytes (stream kinds).
  Definition cursor project := reader bytes (VaList.active project).

  Lemma read_direct kinds :
    ⊢ read_spec (fmt (W:=W) (O:=O) (E:=E)) (BuildCall.physical args kinds)
      (transform erase) (direct kinds).
  Proof.
    exact (decode_inputs bytes (stream kinds) spelling physical legal bounded).
  Qed.

  Lemma read_cursor project :
    ⊢ read_spec (fmt (W:=W) (O:=O) (E:=E)) (BuildCall.cursor args project)
      (transform erase) (cursor project).
  Proof.
    exact (decode_inputs bytes (VaList.active project) spelling physical legal bounded).
  Qed.

  Theorem direct_api kinds entry :
    all -∗ realize (direct kinds) (build_call entry) -∗ api m runtime receiver owned kinds entry.
  Proof.
    iIntros "H Hb".
    iApply (direct_entry with "H [] Hb"). iApply read_direct.
  Qed.

  Theorem cursor_api project entry :
    all -∗ realize (cursor project) (cursor_call entry) -∗
    va_api m runtime receiver owned project entry.
  Proof.
    iIntros "H Hb".
    iApply (cursor_entry with "H [] Hb"). iApply read_cursor.
  Qed.
End Link.
