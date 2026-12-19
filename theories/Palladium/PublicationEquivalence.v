From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  ExceptionDelivery DeliveryLocal DeliveryProgress DeliveryMixed DeliverySteps.
From SnakeEyes.Palladium Require Import Lockstep StackWP StackRuns SequentialInvariant
  PublicationSafety PublicationReverse.

Section Equivalence.
  Context {W Id E Frame Native C K A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable d : delivery W E Task.
  Variable python : participant W Id E Frame C K.
  Variable native : participant W Id E (option Native) A B.
  Local Notation detailed := (mixed choose (delivering d python) native).
  Local Notation short := (mixed choose (committed d python) native).
  Local Notation plain := (control Id E (C + A) (K + B)).
  Local Notation extended := (control Id E ((C + C * E * Task) + A) (K + B)).
  Local Notation lift := (@expand_control Id E C K A B Task).
  Local Notation active c e task ks := (Executing (inl (inr (c,e,task))) ks).

  (* A convenient specialization for bindings whose progress and
     finite path proofs do not depend on the suspended callers.
     Both obligations are restricted to actual fresh raises. *)
  Definition supports_raises :=
    ∀ c w q e u, move python c (w,None) (Continue q (Some e)) u ->
      delivery_safe d (begin_delivery d e) u (λ _, True) ∧
      ∃ t, delivery_path d (begin_delivery d e) u t.

  Theorem publication_equivalence q σ post :
    supports_raises ->
    (adequate (Λ:=stack_language detailed) NotStuck (lift q) σ post <->
      adequate (Λ:=stack_language short) NotStuck q σ post).
  Proof.
    intros H. split.
    - apply (compact_adequate choose d python native post _
        (adequate_invariant (stack_sequence detailed) post)).
      intros c ks w z e u _ Hmove. exact (proj2 (H c w z e u Hmove)).
    - apply (publication_adequate choose d python native post _
        (adequate_invariant (stack_sequence short) post)).
      intros c ks w z e u _ Hmove. exact (proj1 (H c w z e u Hmove)).
  Qed.
End Equivalence.
