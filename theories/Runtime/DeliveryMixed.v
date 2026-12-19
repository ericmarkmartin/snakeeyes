From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution ExceptionDelivery DeliveryLocal LocalEquivalence.

Section Delivery.
  Context {W Id E Frame Native C K A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable d : delivery W E Task.
  Variable python : participant W Id E Frame C K.
  Variable native : participant W Id E (option Native) A B.
  Local Notation detailed := (mixed choose (delivering d python) native).
  Local Notation short := (mixed choose (committed d python) native).

  Lemma delivery_entries : equivalent_entries (delivering d python) (committed d python).
  Proof.
    intros calls key f xs w r t. exact (delivery_local d python calls (launch python key f xs) _ _ _).
  Qed.

  Theorem delivery_calls f xs w r t :
    call (stack_semantics detailed) f xs w r t <-> call (stack_semantics short) f xs w r t.
  Proof. apply replace_participants; [apply delivery_entries|apply same_entries]. Qed.

  Definition expand_code (c : C + A) : (C + C * E * Task) + A :=
    match c with inl b => inl (inl b) | inr a => inr a end.

  Definition expand_control (q : control Id E (C + A) (K + B)) :
      control Id E ((C + C * E * Task) + A) (K + B) :=
    match q with
    | Dispatching f xs ks => Dispatching f xs ks
    | Executing c ks => Executing (expand_code c) ks
    | Returning r ks => Returning r ks
    | Finished r => Finished r
    end.

  Lemma delivery_body c σ r t :
    body_run detailed (expand_code c) σ r t <-> body_run short c σ r t.
  Proof.
    rewrite (replace_body _ _ _ _ _ delivery_entries (same_entries native))
      (body_fixpoint choose (committed d python) native c σ r t).
    destruct c; last done. apply delivery_local.
  Qed.

  Lemma delivery_stack ks r w out t :
    finish_stack detailed ks r w out t <-> finish_stack short ks r w out t.
  Proof.
    induction ks as [|k ks IH] in r,w |- *; first done.
    cbn [finish_stack].
    have Hr : resume_body detailed k r = expand_code (resume_body short k r)
      by destruct k.
    setoid_rewrite Hr. setoid_rewrite delivery_body. by setoid_rewrite IH.
  Qed.

  Lemma delivery_under c σ ks r t :
    run_with_stack detailed (expand_code c) σ ks r t <-> run_with_stack short c σ ks r t.
  Proof.
    unfold run_with_stack. setoid_rewrite delivery_body. by setoid_rewrite delivery_stack.
  Qed.

  (* Both languages retain their original return addresses. A native
     continuation can therefore still be suspended below the caller
     when the delivered operation is replaced by its completed effect. *)
  Theorem delivery_stack_result q σ r t :
    stack_result detailed (expand_control q) σ r t <-> stack_result short q σ r t.
  Proof.
    destruct q as [f xs ks|c ks|reply ks|reply]; cbn [stack_result expand_control].
    - have H : begin_body detailed (select detailed f xs σ.1) f xs =
        expand_code (begin_body short (select short f xs σ.1) f xs).
      { cbn [mixed begin_body select]. by destruct (choose f xs σ.1). }
      by rewrite H delivery_under.
    - apply delivery_under.
    - by rewrite delivery_stack.
    - done.
  Qed.
End Delivery.
