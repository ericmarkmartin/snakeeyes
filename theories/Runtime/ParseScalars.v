From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Integral IntegerWidths IndexedInteger
  Truth Text Codecs ParseArgs ParseUnits ParseSimple.
Local Open Scope Z_scope.

Inductive scalar :=
  | ByteChecked | ByteMask | ShortChecked | ShortMask | IntChecked | IntMask
  | LongChecked | LongMask | WideChecked | WideMask | SignedSize
  | Predicate | Octet | CodePoint.

Definition spelling (a : scalar) : text :=
  [match a with
  | ByteChecked => 98 | ByteMask => 66 | ShortChecked => 104 | ShortMask => 72
  | IntChecked => 105 | IntMask => 73 | LongChecked => 108 | LongMask => 107
  | WideChecked => 76 | WideMask => 75 | SignedSize => 110 | Predicate => 112
  | Octet => 99 | CodePoint => 67
  end].

Record scalar_model (W O E : Type) := Scalars {
  arguments : parser W O E;
  integers : indexed_integer W O E;
  truth : O -> effect W bool E;
  codecs : codec_model W O E;
  mismatch : scalar -> O -> W -> E -> W -> Prop
}.
Arguments Scalars {W O E} _ _ _ _ _.
Arguments arguments {W O E} _.
Arguments integers {W O E} _.
Arguments truth {W O E} _.
Arguments codecs {W O E} _.
Arguments mismatch {W O E} _.

Section Scalars.
  Context {W O E : Type}.
  Variable m : scalar_model W O E.
  Local Notation nums := (integers m).
  Local Notation value := (integer_payload (base nums)).

  Definition predicate x :=
    chain (truth m x) (λ b, succeed (truth_int IsTrue b)).

  (* k and K in Python 3.13 insist on an integer, bypassing __index__.
     B, H and I accept the full index protocol. *)
  Definition mask_builtin a x : effect W Z E :=
    λ w, match value w x with
    | Some z => succeed (z mod 2^64) w
    | None => reject (mismatch m a x) w
    end.

  (* Read the payload, including on subclasses. A Python surrogate
     can be one character, and a zero byte is a valid c argument. *)
  Definition octets w x :=
    match buffer (codecs m) Bytes w x with
    | Some [b] => Some [b]
    | _ => buffer (codecs m) ByteArray w x
    end.

  Definition character a (read : W -> O -> option text) (valid : Z -> Prop) x : effect W Z E :=
    λ w out after, match read w x with
    | Some [n] => valid n /\ succeed n w out after
    | _ => reject (mismatch m a x) w out after
    end.

  Definition convert a x : effect W Z E :=
    match a with
    | ByteChecked => small_integer nums false 8 x
    | ShortChecked => small_integer nums true 16 x
    | IntChecked => small_integer nums true 32 x
    | ByteMask => mask_integer nums 8 x
    | ShortMask => mask_integer nums 16 x
    | IntMask => mask_integer nums 32 x
    | LongChecked => as_long nums x
    | WideChecked => as_long_long nums x
    | SignedSize => indexed_size nums x
    | LongMask | WideMask => mask_builtin a x
    | Predicate => predicate x
    | Octet => character a octets (in_field false 8) x
    | CodePoint => character a (payload (strings (codecs m))) codepoint x
    end.

  Definition scalars := simple (arguments m) spelling convert.

  Lemma int_exact x w n out after :
    value w x = Some n -> in_field true 32 n ->
    convert IntChecked x w out after <-> out = Returned n /\ after = w.
  Proof.
    intros Hn Hfit. have Hlong : in_field true 64 n.
    { change (-2147483648 <= n <= 2147483647) in Hfit.
      change (-9223372036854775808 <= n <= 9223372036854775807). lia. }
    rewrite /convert (small_known nums true 32 x w n out after Hn Hlong).
    destruct out as [z|e].
    - rewrite range_returned. split; [by intros [_ [-> ->]]|by intros [[= ->] ->]].
    - rewrite range_raised. split; [intros [Hbad _]; contradiction|intros [Hbad _]; discriminate].
  Qed.

  Lemma int_too_large x w n out after :
    value w x = Some n -> in_field true 64 n -> ~in_field true 32 n ->
    convert IntChecked x w out after <->
    exists e, out = Raised e /\ raise_integer (base nums) OutsideRange w e after.
  Proof.
    intros Hn Hlong Hbad.
    rewrite /convert (small_known nums true 32 x w n out after Hn Hlong).
    destruct out as [z|e].
    - rewrite range_returned. split; [intros [Hfit _]; contradiction|intros (? & H & _); discriminate].
    - rewrite range_raised. split; [intros [_ H]; by exists e|by intros (? & [= ->] & ?)].
  Qed.

  Lemma builtin_masks a x w out after :
    a = LongMask \/ a = WideMask -> value w x = None ->
    convert a x w out after <-> exists e, out = Raised e /\ mismatch m a x w e after.
  Proof. intros [-> | ->] Hx; by rewrite /convert /mask_builtin Hx. Qed.

  Lemma point_exact x w z out after :
    string_view (strings (codecs m)) w x [z] ->
    convert CodePoint x w out after <-> out = Returned z /\ after = w.
  Proof.
    intros [Hread Hvalid]. inversion Hvalid; subst.
    rewrite /convert /character Hread. split; [by intros [_ H]|done].
  Qed.

  Lemma truth_exact x w out after :
    convert Predicate x w out after <->
    exists result, truth m x w result after /\
      out = match result with
        | Returned b => Returned (truth_int IsTrue b)
        | Raised e => Raised e
        end.
  Proof.
    split.
    - intros ([b|e] & mid & Hstep & -> & ->); [by exists (Returned b)|by exists (Raised e)].
    - intros ([b|e] & Hstep & ->); [by exists (Returned b), after|by exists (Raised e), after].
  Qed.

  (* The second conversion starts in the world produced by the first.
     Failure of p leaves n untouched. Failure of n keeps the flag. *)
  Definition pair_result b (r : api_result Z E) :=
    prefix (truth_int IsTrue b) (single_result r).

  Lemma truth_size x y w r after :
    collect convert [Predicate;SignedSize] [x;y] w r after <->
      (exists e, truth m x w (Raised e) after /\ r = stopped 1 e) \/
      exists b mid out, truth m x w (Returned b) mid /\
        indexed_size nums y mid out after /\ r = pair_result b out.
  Proof.
    split.
    - intros (first & mid & Hfirst & Hrest).
      apply truth_exact in Hfirst as ([b|e] & Htruth & ->).
      + destruct Hrest as (tail & (out & final & Hread & Htail) & ->).
        right. exists b, mid, out. split; first done.
        destruct out as [n|e].
        * destruct Htail as (last & [-> ->] & ->). done.
        * by destruct Htail as [-> ->].
      + destruct Hrest as [-> ->]. left. by exists e.
    - intros [(e & Htruth & ->)|(b & mid & out & Htruth & Hread & ->)].
      + exists (Raised e), after. split; last done. apply truth_exact. by exists (Raised e).
      + exists (Returned (truth_int IsTrue b)), mid. split.
        * apply truth_exact. by exists (Returned b).
        * exists (single_result out). split; last done. exists out, after. split; first done.
          destruct out; last done. by exists (omitted 0).
  Qed.
End Scalars.
