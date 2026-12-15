From Stdlib Require Import ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Ssize Integer Number.
Local Open Scope Z_scope.

(* Py_hash_t shares the signed range of Py_ssize_t. The range of a
   reduced integer hash can be smaller. On 64-bit CPython the modulus is
   2^61 - 1, on 32-bit CPython it is 2^31 - 1. *)
Record hash_domain (maximum : Z) := {
  modulus : Z;
  valid_modulus : 1 < modulus <= maximum
}.
Arguments modulus {maximum} _.
Arguments valid_modulus {maximum} _.

Definition domain64 : hash_domain (2^63 - 1) :=
  Build_hash_domain (2^63 - 1) (2^61 - 1) ltac:(split; compute; easy).
Definition domain32 : hash_domain (2^31 - 1) :=
  Build_hash_domain (2^31 - 1) (2^31 - 1) ltac:(split; compute; easy).

Definition reserve_error n := if n =? -1 then -2 else n.

Lemma reserved_distinct n : reserve_error n <> -1.
Proof. unfold reserve_error. destruct (Z.eqb_spec n (-1)); lia. Qed.

Section Arithmetic.
  Context {maximum : Z}.
  Variable domain : hash_domain maximum.

  Definition remap (n : py_ssize_t maximum) : hash_value maximum.
  Proof.
    assert (Hfits : -(maximum + 1) <= reserve_error (ssize_value n) <= maximum).
    { pose proof (ssize_range n). pose proof (valid_modulus domain).
      unfold reserve_error. destruct (Z.eqb_spec (ssize_value n) (-1)); lia. }
    refine {| hash_signed := Build_py_ssize_t maximum _ Hfits |}. apply reserved_distinct.
  Defined.

  Definition signed_residue n :=
    let r := Z.abs n mod modulus domain in if n <? 0 then -r else r.

  Lemma residue_bound n : -(modulus domain) < signed_residue n < modulus domain.
  Proof.
    pose proof (valid_modulus domain). pose proof (Z.mod_pos_bound (Z.abs n) (modulus domain) ltac:(lia)).
    unfold signed_residue. destruct (n <? 0); lia.
  Qed.

  Definition integer_hash (n : Z) : hash_value maximum.
  Proof.
    apply remap. refine {| ssize_value := signed_residue n |}.
    pose proof (residue_bound n). pose proof (valid_modulus domain). lia.
  Defined.

  (* The Python slot preserves a fitting return value even when its
     ordinary integer hash would be different. *)
  Definition callback_hash n :=
    match as_ssize maximum (Some n) with
    | Returned size => remap size
    | Raised _ => integer_hash n
    end.

  Lemma callback_fits n :
    -(maximum + 1) <= n <= maximum -> hash_Z (callback_hash n) = reserve_error n.
  Proof.
    intros Hn. destruct (as_ssize_fits _ _ Hn) as (size & Hsize & Hvalue).
    rewrite /callback_hash Hsize. change (reserve_error (ssize_value size) = reserve_error n). by rewrite Hvalue.
  Qed.

  Lemma callback_large n :
    ~ (-(maximum + 1) <= n <= maximum) ->
    hash_Z (callback_hash n) = reserve_error (signed_residue n).
  Proof. intros Hn. by rewrite /callback_hash (as_ssize_overflow _ _ Hn). Qed.

  Lemma small_integer_hash n :
    - modulus domain < n < modulus domain -> hash_Z (integer_hash n) = reserve_error n.
  Proof.
    intros Hn. change (reserve_error (signed_residue n) = reserve_error n). unfold signed_residue.
    destruct (Z.ltb_spec n 0); [rewrite Z.abs_neq|rewrite Z.abs_eq]; try lia.
    - rewrite (Z.mod_small (-n) (modulus domain) ltac:(lia)). by rewrite Z.opp_involutive.
    - by rewrite (Z.mod_small n (modulus domain) ltac:(lia)).
  Qed.
End Arithmetic.

Example fitting_modulus :
  hash_Z (callback_hash domain64 (2^61 - 1)) = 2^61 - 1 /\
  hash_Z (integer_hash domain64 (2^61 - 1)) = 0.
Proof. by split. Qed.

Example reserved_overflow :
  hash_Z (callback_hash domain64 (- (2^122))) = -2.
Proof. done. Qed.


Record hash_validation (W O E : Type) := {
  hash_payload : W -> O -> option Z;
  cast_failure : conversion_error -> W -> E -> W -> Prop;
  clear_cast : E -> W -> W -> Prop;
  hash_type_error : W -> E -> W -> Prop;
  release_hash : O -> option E -> W -> W -> Prop
}.
Arguments hash_payload {W O E} _.
Arguments cast_failure {W O E} _.
Arguments clear_cast {W O E} _.
Arguments hash_type_error {W O E} _.
Arguments release_hash {W O E} _.

Section Validation.
  Context {W O E : Type} {maximum : Z}.
  Variable domain : hash_domain maximum.
  Variable model : hash_validation W O E.
  Local Notation result := (api_result (hash_value maximum) E).

  (* An overflow is internal to this operation. Clearing it can run
     code, so the fallback reads the surviving integer in the new world.
     It calls the built-in integer hash, ignoring any subclass slot. *)
  Definition cast_hash obj n w (out : result) after :=
    match as_ssize maximum (Some n) with
    | Returned size => out = Returned (remap domain size) /\ after = w
    | Raised why =>
        exists e mid, cast_failure model why w e mid /\ clear_cast model e mid after /\
          hash_payload model after obj = Some n /\ out = Returned (integer_hash domain n)
    end.

  Definition finish_hash obj w (out : result) after :=
    match hash_payload model w obj with
    | Some n => cleanup (release_hash model) obj (cast_hash obj n) w out after
    | None => exists mid, release_hash model obj None w mid /\
        reject (hash_type_error model) mid out after
    end.

  Lemma cast_value obj n w out after :
    cast_hash obj n w out after -> out = Returned (callback_hash domain n).
  Proof.
    rewrite /cast_hash /callback_hash. destruct (as_ssize maximum (Some n)).
    - by intros [-> _].
    - by intros (e & mid & _ & _ & _ & ->).
  Qed.

  Lemma finish_integer obj n w out after :
    hash_payload model w obj = Some n -> finish_hash obj w out after ->
    out = Returned (callback_hash domain n) /\
    exists mid, cast_hash obj n w out mid /\ release_hash model obj None mid after.
  Proof.
    intros Hn. rewrite /finish_hash Hn. intros (mid & Hcast & Hdrop).
    pose proof (cast_value _ _ _ _ _ Hcast) as ->.
    split; first done. by exists mid.
  Qed.

  Lemma finish_fits obj n w out after :
    hash_payload model w obj = Some n -> -(maximum + 1) <= n <= maximum ->
    finish_hash obj w out after <->
      out = Returned (callback_hash domain n) /\ release_hash model obj None w after.
  Proof.
    intros Hpayload Hbounds. destruct (as_ssize_fits _ _ Hbounds) as (size & Hsize & _).
    rewrite /finish_hash Hpayload /cleanup /cast_hash /callback_hash Hsize.
    split; [by intros (mid & [-> ->] & H)|intros [-> H]; by exists w].
  Qed.

  Lemma finish_overflow obj n w out after :
    hash_payload model w obj = Some n -> ~ (-(maximum + 1) <= n <= maximum) ->
    finish_hash obj w out after <->
      out = Returned (integer_hash domain n) /\
      exists e mid cleared, cast_failure model SsizeOverflow w e mid /\
        clear_cast model e mid cleared /\ hash_payload model cleared obj = Some n /\
        release_hash model obj None cleared after.
  Proof.
    intros Hpayload Hbounds.
    rewrite /finish_hash Hpayload /cleanup /cast_hash (as_ssize_overflow _ _ Hbounds).
    split.
    - intros (cleared & (e & mid & Hfailure & Hclear & Hpayload' & ->) & Hdrop).
      split; first done. by exists e,mid,cleared.
    - intros [-> (e & mid & cleared & Hfailure & Hclear & Hpayload' & Hdrop)].
      exists cleared. split; last done. by exists e,mid.
  Qed.

  Lemma finish_invalid obj w out after :
    hash_payload model w obj = None ->
    finish_hash obj w out after <->
      exists e mid, release_hash model obj None w mid /\ out = Raised e /\
        hash_type_error model mid e after.
  Proof.
    intros Hbad. rewrite /finish_hash Hbad /reject. split.
    - intros (mid & Hdrop & e & -> & Herr). by exists e,mid.
    - intros (e & mid & Hdrop & -> & Herr). exists mid. split; first done. by exists e.
  Qed.
End Validation.
