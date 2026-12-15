From Stdlib Require Import ZArith Lia Bool ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects Ssize Integer Integral
  IntegerWidths Methods MethodIndex.
Local Open Scope Z_scope.

(* A primitive integer conversion can release its temporary on either
   side of overflow reporting. Retain the identity until that decision. *)
Record indexed_integer (W O E : Type) := IndexedInteger {
  base : integral_model W O E;
  index : O -> effect W (O * Z) E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments IndexedInteger {W O E} _ _ _.
Arguments base {W O E} _.
Arguments index {W O E} _.
Arguments release {W O E} _.

Definition through_methods {W Slot E} `{Countable Id}
    (methods : method_model W Id Slot E) (p : index_protocol W Id E) :=
  IndexedInteger (numbers p) (method_index methods p) (release_index p).

Section Conversions.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Local Notation ints := (base m).
  Local Notation drop := (release m).

  Definition indexed_model : integral_model W O E := {|
    integer_payload := integer_payload ints;
    invoke_index := λ x, chain (index m x) (λ r, cleanup drop r.1 (succeed r.2));
    raise_integer := raise_integer ints;
    build_int := build_int ints;
    exact_integer := exact_integer ints;
    boolean := boolean ints
  |}.

  Definition in_range_or_raise sign width n : effect W Z E :=
    if fits sign width n then succeed n else reject (raise_integer ints OutsideRange).

  Lemma range_returned sign width n w z after :
    in_range_or_raise sign width n w (Returned z) after <->
    in_field sign width n /\ z = n /\ after = w.
  Proof.
    rewrite /in_range_or_raise /fits /in_field.
    destruct (Z.leb_spec (low sign width) n), (Z.leb_spec n (high sign width)); simpl.
    1: split; [intros [[= ->] ->]; done|intros [_ [-> ->]]; done].
    all: split; [intros (? & Hbad & _); discriminate|intros [[? ?] _]; lia].
  Qed.

  Lemma range_raised sign width n w e after :
    in_range_or_raise sign width n w (Raised e) after <->
    ~in_field sign width n /\ raise_integer ints OutsideRange w e after.
  Proof.
    rewrite /in_range_or_raise /fits /in_field.
    destruct (Z.leb_spec (low sign width) n), (Z.leb_spec n (high sign width)); simpl.
    1: split; [intros [Hbad _]; discriminate|intros [Hbad _]; by exfalso; apply Hbad].
    all: split; [intros (err & [= ->] & Herr); split; [lia|done]|intros [_ Herr]; by exists e].
  Qed.

  (* PyLong_AsLong reports overflow after PyLong_AsLongAndOverflow
     has disposed of a temporary index result. *)
  Definition as_long x := narrow indexed_model CheckedSigned long_max x.

  Definition small_integer sign width x :=
    chain (as_long x) (in_range_or_raise sign width).

  Definition mask_integer width x :=
    chain (narrow indexed_model MaskUnsigned ulong_max x)
      (λ n, succeed (n mod (2 ^ width))).

  (* PyLong_AsLongLong only needs a temporary for a non-integer.
     _PyLong_AsByteArray can already have installed the error when
     DECREF executes. *)
  Definition as_long_long x : effect W Z E :=
    λ w, match integer_payload ints w x with
    | Some n => in_range_or_raise true 64 n w
    | None => chain (index m x)
        (λ r, cleanup drop r.1 (in_range_or_raise true 64 r.2)) w
    end.

  (* The n parser always asks for a reference from _PyNumber_Index.
     The returned integer is then read with PyLong_AsSsize_t. *)
  Definition read_size n : effect W Z E :=
    match as_ssize long_max (Some n) with
    | Returned z => succeed (ssize_value z)
    | Raised _ => reject (raise_integer ints OutsideRange)
    end.

  Definition indexed_size x :=
    chain (index m x) (λ r, cleanup drop r.1 (read_size r.2)).

  Lemma size_fits n : in_field true 64 n -> read_size n = succeed n.
  Proof.
    intros Hn. destruct (as_ssize_fits long_max n Hn) as (z & Hz & He).
    by rewrite /read_size Hz He.
  Qed.

  Lemma size_overflow n : ~in_field true 64 n ->
    read_size n = reject (raise_integer ints OutsideRange).
  Proof. intros Hn. by rewrite /read_size (as_ssize_overflow long_max n Hn). Qed.

  Lemma indexed_size_returned x w n after :
    indexed_size x w (Returned n) after <->
    exists temp mid, index m x w (Returned (temp,n)) mid /\
      in_field true 64 n /\ drop temp None mid after.
  Proof.
    rewrite /indexed_size chain_returned. split.
    - intros ([tmp z] & mid & Hstep & ready & Hz & Hdrop).
      change (read_size z mid (Returned n) ready) in Hz.
      destruct (decide (in_field true 64 z)) as [Hfit|Hbad].
      + rewrite (size_fits z Hfit) in Hz. destruct Hz as [[= ->] ->]. by exists tmp, mid.
      + rewrite (size_overflow z Hbad) in Hz. destruct Hz as (e & H & _). discriminate.
    - intros (tmp & mid & Hstep & Hfit & Hdrop). exists (tmp,n), mid. split; first done.
      exists mid. split; last done. by rewrite (size_fits n Hfit).
  Qed.

  Lemma indexed_size_raised x w e after :
    indexed_size x w (Raised e) after <->
    index m x w (Raised e) after \/
    exists tmp z mid ready, index m x w (Returned (tmp,z)) mid /\
      ~in_field true 64 z /\ raise_integer ints OutsideRange mid e ready /\
      drop tmp (Some e) ready after.
  Proof.
    rewrite /indexed_size chain_raised. split; intros [H|H]; try by left.
    - destruct H as ([tmp z] & mid & Hstep & ready & Hz & Hdrop).
      change (read_size z mid (Raised e) ready) in Hz.
      destruct (decide (in_field true 64 z)) as [Hfit|Hbad].
      + rewrite (size_fits z Hfit) in Hz. destruct Hz as [H _]. discriminate.
      + rewrite (size_overflow z Hbad) in Hz. destruct Hz as (err & [= ->] & Herr).
        right. by exists tmp, z, mid, ready.
    - destruct H as (tmp & z & mid & ready & Hstep & Hbad & Herr & Hdrop).
      right. exists (tmp,z), mid. split; first done. exists ready. split; last done.
      rewrite (size_overflow z Hbad). by exists e.
  Qed.

  Lemma as_long_raised x w e after :
    integer_payload ints w x = None ->
    as_long x w (Raised e) after <->
      index m x w (Raised e) after \/
      exists tmp z mid ready, index m x w (Returned (tmp,z)) mid /\
        ~in_field true 64 z /\ drop tmp None mid ready /\
        raise_integer ints OutsideRange ready e after.
  Proof.
    intros Hx. split.
    - intros H. inversion H as [err a Hget| | |z ready err a _ Hget Hrange Herr]; subst;
        rewrite /extract /indexed_model /= Hx in Hget.
      + apply chain_raised in Hget as [Hindex|(? & ? & _ & ? & [Hbad _] & _)]; [by left|discriminate].
      + apply chain_returned in Hget as ([tmp n] & mid & Hindex & k & [[= He] ->] & Hdrop).
        simpl in He. subst z. right. by exists tmp, n, mid, ready.
    - intros [Hindex|(tmp & z & mid & ready & Hindex & Hbad & Hdrop & Herr)].
      + apply ExtractionError. rewrite /extract /indexed_model /= Hx. apply chain_raised. by left.
      + eapply Overflow with (n:=z) (mid:=ready); [done| |exact Hbad|done].
        rewrite /extract /indexed_model /= Hx. apply chain_returned.
        exists (tmp,z), mid. split; first done. by exists mid.
  Qed.

  Lemma read_size_checked n : read_size n = in_range_or_raise true 64 n.
  Proof.
    rewrite /in_range_or_raise /fits. destruct (Z.leb_spec (low true 64) n),
      (Z.leb_spec n (high true 64)); simpl.
    1: apply size_fits; done.
    all: apply size_overflow; rewrite /in_field; lia.
  Qed.

  Lemma as_long_long_index x w out after :
    integer_payload ints w x = None ->
    as_long_long x w out after <-> indexed_size x w out after.
  Proof.
    intros Hx. rewrite /as_long_long Hx /indexed_size /chain.
    split; intros (q & mid & Hq & H); exists q, mid; split; first done;
      destruct q; simpl in *; by rewrite ?read_size_checked in H *.
  Qed.

  Lemma small_known sign width x w z out after :
    integer_payload ints w x = Some z -> in_field true 64 z ->
    small_integer sign width x w out after <->
    in_range_or_raise sign width z w out after.
  Proof.
    intros Hx Hfit. split.
    - intros ([n|e] & ready & Hlong & Hnext);
        inversion Hlong as [err a Hget| |v a _ Hget _|v mid err a _ Hget Hbad Herr];
        subst; try discriminate; rewrite /extract /indexed_model /= Hx in Hget.
      all: destruct Hget as [[= ->] ->]; try done.
    - intros H. exists (Returned z), w. split; last done.
      apply Fits; [done|by rewrite /extract /indexed_model /= Hx|done].
  Qed.

  Lemma masked_known width x w n out after :
    integer_payload ints w x = Some n -> 0 <= width <= 64 ->
    mask_integer width x w out after <-> out = Returned (n mod 2^width) /\ after = w.
  Proof.
    intros Hx Hw. have Hmask : n mod (ulong_max + 1) mod 2^width = n mod 2^width.
    { apply Z.mod_mod_divide. exists (2^(64-width)).
      rewrite -Z.pow_add_r; try lia. rewrite Z.sub_add. done. }
    split.
    - intros (r & mid & Hget & Hdone).
      destruct (mask_known indexed_model ulong_max x w n r mid Hx Hget) as [-> ->].
      by rewrite /succeed Hmask in Hdone.
    - intros [-> ->]. exists (Returned (n mod (ulong_max + 1))), w. split.
      + apply Masked; first done. by rewrite /extract /indexed_model /= Hx.
      + by rewrite /succeed Hmask.
  Qed.
End Conversions.

Lemma indexed_method_model {W Slot E} `{Countable Id}
    (methods : method_model W Id Slot E) (p : index_protocol W Id E) :
  indexed_model (through_methods methods p) = method_integers methods p.
Proof. done. Qed.
