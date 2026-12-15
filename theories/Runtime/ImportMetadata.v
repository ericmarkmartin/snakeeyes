From Stdlib Require Import String List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata Integral Lookup Names.
Import ListNotations.
Local Open Scope Z_scope.

Definition cpython313 := ascii "cpython-313".
Definition little_endian a b c d := a + 256 * (b + 256 * (c + 256 * d)).
Definition magic313 := little_endian 243 13 13 10.

Example header313 : magic313 = 168627699.
Proof. reflexivity. Qed.

Record import_data (W O E : Type) := {
  bootstrap : W -> O;
  names : name_model W O E;
  numbers : integral_model W O E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments bootstrap {W O E} _.
Arguments names {W O E} _.
Arguments numbers {W O E} _.
Arguments release {W O E} _.

Section Number.
  Context {W O E : Type}.
  Variable m : import_data W O E.
  Variable maximum : Z.

  Definition external : effect W O E := fun w =>
    read_name (names m) Attribute (bootstrap m w) (ascii "_bootstrap_external") w.

  Definition raw_magic obj : effect W O E :=
    read_name (names m) Attribute obj (ascii "_RAW_MAGIC_NUMBER").

  (* Both attributes can be changed by Python. Release the external
     module before attempting the index conversion on the second value. *)
  Definition magic_number : effect W Z E :=
    chain external (fun ext =>
      chain (cleanup (release m) ext (raw_magic ext)) (fun x =>
        cleanup (release m) x (narrow (numbers m) CheckedSigned maximum x))).

  Definition stable_magic w n :=
    exists ext x,
      (forall r mid, external w r mid -> r = Returned ext /\ mid = w) /\
      (forall r mid, raw_magic ext w r mid -> r = Returned x /\ mid = w) /\
      (forall mid, release m ext None w mid -> mid = w) /\
      integer_payload (numbers m) w x = Some n /\ bounds CheckedSigned maximum n /\
      (forall mid, release m x None w mid -> mid = w).

  Lemma signed_value x w n out after :
    integer_payload (numbers m) w x = Some n -> bounds CheckedSigned maximum n ->
    narrow (numbers m) CheckedSigned maximum x w out after ->
    out = Returned n /\ after = w.
  Proof.
    intros Hval Hfit H. inversion H; subst; try discriminate;
      match goal with
      | H : extract _ _ _ _ _ _ |- _ => unfold extract in H; rewrite Hval in H
      end; intuition congruence.
  Qed.

  Lemma known_magic w n out after :
    stable_magic w n -> magic_number w out after -> out = Returned n /\ after = w.
  Proof.
    intros (ext & x & Hext & Hraw & Hdrop & Hval & Hfit & Hlast).
    intros (first & start & H & Hnext). destruct (Hext _ _ H) as [-> ->].
    destruct Hnext as (second & mid & (got & Hraw' & Hd) & Hnext).
    destruct (Hraw _ _ Hraw') as [-> ->]. rewrite (Hdrop _ Hd) in Hnext.
    destruct Hnext as (done & Hnarrow & Hrelease).
    destruct (signed_value _ _ _ _ _ Hval Hfit Hnarrow) as [-> ->]. split; first done.
    by apply Hlast.
  Qed.

  Lemma successful_number w n after :
    magic_number w (Returned n) after -> bounds CheckedSigned maximum n.
  Proof.
    unfold magic_number. rewrite chain_returned.
    intros (ext & mid & _ & H). rewrite chain_returned in H.
    destruct H as (obj & ready & _ & done & H & _). by inversion H; subst.
  Qed.
End Number.
