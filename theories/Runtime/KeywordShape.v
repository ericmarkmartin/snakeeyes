From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text ParseArgs ParseUnits ParseSparse
  ObjectFormat KeywordFormat.

(* Recover the shape of a format already checked against its unit model.
   A separator survives, and each ordinary unit contributes a single O.
   The suffix following ':' or ';' remains opaque. This pass alone is
   deliberately insufficient to validate a format or a va_list. *)
Fixpoint erase (bytes : text) : text :=
  match bytes with
  | [] => []
  | b::rest =>
      if (Z.eqb b 58 || Z.eqb b 59)%bool then bytes
      else if (Z.eqb b 124 || Z.eqb b 36)%bool then b :: erase rest
      else if (Z.eqb b 42 || Z.eqb b 33 || Z.eqb b 38 || Z.eqb b 35)%bool
           then erase rest else 79%Z :: erase rest
  end.

Definition read bytes := KeywordFormat.read (erase bytes).

Section Erasure.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.

  Definition one a := forall bytes,
    erase (spelling m a ++ bytes) = 79%Z :: erase bytes.

  Lemma strip us bytes :
    Forall one us ->
    erase (flat_map (spelling m) us ++ bytes) = repeat 79%Z (length us) ++ erase bytes.
  Proof.
    intros H. induction H as [|a us Ha Hall IH]; first done.
    cbn [flat_map length repeat]. by rewrite -app_assoc (Ha _) IH.
  Qed.

  Lemma with_mark n b bytes :
    b = 124%Z \/ b = 36%Z ->
    erase ((if Nat.eqb n 0 then [] else [b]) ++ bytes) =
      (if Nat.eqb n 0 then [] else [b]) ++ erase bytes.
  Proof. intros [-> | ->]; by destruct n. Qed.

  Lemma body_exact p us tail :
    arity p = length us -> Forall one us ->
    erase (body m p us ++ tail) = format p ++ erase tail.
  Proof.
    intros Hlen Hall. unfold body, format.
    have Hleft := Forall_take _ (required p) _ Hall.
    have Hmid := Forall_take _ (optional p) _ (Forall_drop _ (required p) _ Hall).
    have Hlast := Forall_drop _ (ParseArgs.positional p) _ Hall.
    rewrite -!app_assoc (strip _ _ Hleft) (with_mark _ 124%Z _ (or_introl eq_refl))
      (strip _ _ Hmid) (with_mark _ 36%Z _ (or_intror eq_refl)) (strip _ _ Hlast).
    unfold arity,ParseArgs.positional in *. rewrite !length_take !length_drop.
    rewrite !Nat.min_l; try lia.
    by replace (length us - (required p + optional p))%nat with (keyword_only p) by lia.
  Qed.

  Theorem recover p us bytes names :
    format_ok m p us bytes names -> Forall one us -> read bytes = Some p.
  Proof.
    intros (Hlen & _ & _ & Hbytes) Hall.
    apply KeywordFormat.read_matches. rewrite /matches.
    apply with_suffix in Hbytes as (tail & -> & Htail).
    rewrite (body_exact p us tail Hlen Hall).
    apply with_suffix. exists (erase tail). split; first done.
    by apply suffix_shape in Htail as [->|[more [-> | ->]]].
  Qed.
End Erasure.
