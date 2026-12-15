From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import ParseChoice.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ParseViews
        SnakeEyes.CAPI.ParseStrings.

(* The same signature directs both the flat variadic call and the
   interpretation of a cursor. Count every pointer before zipping. *)
Record tail_types {D K} (abi : projection D K) := TailTypes {
  types : K -> list VaList.pointer_kind;
  size : forall k, length (types k) = width abi k
}.
Arguments TailTypes {D K abi} _ _.
Arguments types {D K abi} _.
Arguments size {D K abi} _.

Section Projection.
  Context {D K : Type}.
  Variable abi : projection D K.
  Variable signature : tail_types abi.

  Definition cursor_args d :=
    zip_with VaList.Ptr (types signature (classify abi d)) (spread abi d).

  Lemma cursor_length d : length (cursor_args d) = length (spread abi d).
  Proof. by rewrite /cursor_args length_zip_with size checked Nat.min_id. Qed.

  Lemma cursor_addresses d :
    (λ a, match a with VaList.Ptr _ p => p | _ => NULL_loc end) <$> cursor_args d =
      spread abi d.
  Proof.
    have H : length (types signature (classify abi d)) = length (spread abi d)
      by rewrite size checked.
    rewrite /cursor_args. generalize (types signature (classify abi d)) (spread abi d) H.
    intros ks ps. revert ps. induction ks as [|k ks IH]; intros [|p ps] Hlen; try done.
    simpl. f_equal. apply IH. by injection Hlen.
  Qed.
End Projection.
Arguments cursor_args {D K abi} _.

Definition join {D K F L} {abi : projection D K} {other : projection F L}
    (first : tail_types abi) (second : tail_types other) : tail_types (combine abi other).
Proof.
  refine (TailTypes (λ t, match t with inl a => types first a | inr b => types second b end) _).
  intros [a|b]; [exact (size first a)|exact (size second b)].
Defined.

(* The argument list records the C types when supplied to the call.
   The skip code can retrieve pointers under a different spelling.
   The binding assumes the pinned target's variadic calling convention. *)
Definition guard_types : tail_types guards.
Proof.
  refine (TailTypes (λ flag : bool, if flag then [VaList.TypeObject; VaList.ObjectOut]
    else [VaList.ObjectOut]) _). by intros [].
Defined.

Definition view_types : tail_types views :=
  TailTypes (abi:=views) (λ kind, [match kind with
    | ParseViews.Descriptor => VaList.Buffer
    | ParseViews.Character => VaList.StringOut
    | ParseViews.Untyped => VaList.VoidOut
    end]) (λ _,eq_refl).

Definition scalar_types : tail_types scalars :=
  TailTypes (abi:=scalars) (λ kind, [match kind with
    | ParseScalars.CharOut => VaList.MutableString
    | ParseScalars.LongLongOut => VaList.LongLongOut true
    | ParseScalars.ULongLongOut => VaList.LongLongOut false
    | _ => VaList.IntOut (ParseScalars.machine kind)
    end]) (λ _,eq_refl).

Definition with_size (flag : bool) := if flag then [VaList.IntOut ssize_t] else [].

Definition string_types : tail_types strings.
Proof.
  refine (TailTypes (λ k : ParseStrings.qualifier * bool, (match k.1 with
    | ParseStrings.TextPtr => VaList.CStringOut
    | ParseStrings.BytePtr => VaList.StringOut
    end) :: with_size k.2) _). by intros [q []].
Defined.

Definition encoded_types : tail_types encoded.
Proof.
  refine (TailTypes (λ flag, VaList.CString :: VaList.StringOut :: with_size flag) _).
  by intros [].
Defined.

Definition converter_types {S} : tail_types (@converters S) :=
  TailTypes (abi:=@converters S) (λ _, [VaList.Converter; VaList.VoidPtr]) (λ _,eq_refl).
