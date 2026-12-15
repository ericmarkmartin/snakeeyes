From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Integral Text Codecs.
Local Open Scope Z_scope.

(* The spelling determines how to read an argument. b, B and h use
   the whole promoted value on the pinned runtime. Only c takes a
   low octet. C checks a Python code point, including surrogates. *)
Inductive form :=
  | Byte | UByte | Short | UShort | Int | UInt | Size
  | Long | ULong | LongLong | ULongLong | Octet | Character.

Definition spelling (a : form) : text :=
  [match a with
   | Byte => 98 | UByte => 66 | Short => 104 | UShort => 72
   | Int => 105 | UInt => 73 | Size => 110 | Long => 108
   | ULong => 107 | LongLong => 76 | ULongLong => 75
   | Octet => 99 | Character => 67
   end].

Inductive request := Number (n : Z) | SingleByte (b : Z) | Ordinal (n : Z).

Definition interpret a n :=
  match a with
  | Octet => SingleByte (n mod 256)
  | Character => Ordinal n
  | _ => Number n
  end.

Section Build.
  Context {W O E : Type}.
  Variable im : integral_model W O E.
  Variable cm : codec_model W O E.

  Definition make (what : request) : effect W O E :=
    match what with
    | Number n => construct im MakeInt n
    | SingleByte b => input_call cm (CopyBytes Bytes) [b]
    | Ordinal n => ordinal (strings cm) n
    end.
  Definition scalar (a : form * Z) := make (interpret a.1 a.2).

  Definition result (what : request) w x :=
    match what with
    | Number n => exact_integer im w x /\ integer_payload im w x = Some n
    | SingleByte b => 0 <= b < 256 /\ buffer cm Bytes w x = Some [b]
    | Ordinal n => codepoint n /\ string_view (strings cm) w x [n]
    end.

  Theorem payload a n w x after :
    scalar (a,n) w (Returned x) after -> result (interpret a n) after x.
  Proof.
    destruct a; cbn [scalar interpret fst snd make construct result input_call];
      try by intros [_ H].
    - intros [_ Hb]. split; last done. apply Z.mod_pos_bound. lia.
    - rewrite /ordinal. destruct (andb _ _) eqn:H; last by intros (e & Hbad & _).
      intros [_ Hs]. split; last done. apply Bool.andb_true_iff in H as [Hlo Hhi].
      by split; apply Z.leb_le.
  Qed.

  Lemma invalid_ordinal n w out after :
    ~ codepoint n ->
    scalar (Character,n) w out after <->
      exists e, out = Raised e /\ fail_text (strings cm) BadOrdinal w e after.
  Proof.
    intros Hbad. cbn [scalar interpret fst snd make]. rewrite /ordinal.
    destruct (andb _ _) eqn:H; last done.
    apply Bool.andb_true_iff in H as [Hlo Hhi]. exfalso. apply Hbad. by split; apply Z.leb_le.
  Qed.
End Build.
