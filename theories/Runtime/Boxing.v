From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Effects Ssize Length Integral.
Local Open Scope Z_scope.

Section Boxing.
  Context {W Id E : Type}.
  Variable model : integral_model W Id E.

  (* Use the same constructor as the public integer APIs. Success can
     reuse a cached identity. Even a bounded scalar can fail to box. *)
  Definition box_integer (z : Z) : effect W Id E := construct model MakeInt z.
  Definition box_length {max} (n : length_value max) : effect W Id E :=
    box_integer (length_Z n).

  Lemma box_integer_returned z w x after :
    box_integer z w (Returned x) after <->
    build_int model z w (Returned x) after /\ exact_integer model after x /\
    integer_payload model after x = Some z.
  Proof. reflexivity. Qed.

  Lemma box_integer_raised z w e after :
    box_integer z w (Raised e) after <-> build_int model z w (Raised e) after.
  Proof. unfold box_integer, construct. tauto. Qed.

  Lemma unbox_integer z w x mid policy out after :
    box_integer z w (Returned x) mid -> extract model policy x mid out after ->
    out = Returned z /\ after = mid.
  Proof.
    intros [_ [_ Hpayload]]. unfold extract. rewrite Hpayload. auto.
  Qed.

  Context {max : Z}.
  Variable size : Id -> effect W (length_value max) E.

  (* This is the body once the callee is known. Resolving a spelling in
     a namespace is a separate operation. *)
  Definition boxed_size (obj : Id) : effect W Id E :=
    chain (size obj) box_length.

  Lemma boxed_size_returned obj w x after :
    boxed_size obj w (Returned x) after <->
    exists n mid, size obj w (Returned n) mid /\
      build_int model (length_Z n) mid (Returned x) after /\
      exact_integer model after x /\ integer_payload model after x = Some (length_Z n).
  Proof. unfold boxed_size. rewrite chain_returned. reflexivity. Qed.

  Lemma boxed_size_raised obj w e after :
    boxed_size obj w (Raised e) after <->
    size obj w (Raised e) after \/
    exists n mid, size obj w (Returned n) mid /\ build_int model (length_Z n) mid (Raised e) after.
  Proof.
    unfold boxed_size. rewrite chain_raised. split.
    - intros [H|[n [mid [Hs [Hb _]]]]]; eauto.
    - intros [H|[n [mid [Hs Hb]]]]; [now left|]. right.
      exists n, mid. split; [assumption|]. now apply box_integer_raised.
  Qed.

  Lemma boxed_size_result obj w x after :
    boxed_size obj w (Returned x) after ->
    exact_integer model after x /\
    exists z, 0 <= z <= max /\ integer_payload model after x = Some z.
  Proof.
    rewrite boxed_size_returned. intros (n & mid & _ & _ & Htype & Hpayload).
    split; [assumption|]. exists (length_Z n). split; [|assumption].
    split; [apply length_nonnegative|apply ssize_range].
  Qed.

  (* Only the size operation runs when it raises. The constructor sees
     its final world on success, including any callback mutations. *)
  Lemma boxed_known_size obj w n mid out after :
    (forall seen next, size obj w seen next -> seen = Returned n /\ next = mid) ->
    boxed_size obj w out after -> box_length n mid out after.
  Proof.
    intros Hknown [seen [next [Hs Hk]]]. destruct (Hknown _ _ Hs) as [-> ->].
    exact Hk.
  Qed.
End Boxing.
