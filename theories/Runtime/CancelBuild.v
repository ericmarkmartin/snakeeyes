From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Indexed Construction.

Local Open Scope Z_scope.

Section Cancel.
  Context {W O E : Type}.
  Variable model : construction_model W O E.

  (* The builder may have no public descriptor or graph root. Its
     cancellation accounts for the private allocation even when no
     PyObject references were ever stored in it. *)
  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.

  Definition cancel_build kind n w (out : api_result unit E) after :=
    exists result mid, create model kind n w result mid /\
      match result with
      | Returned x => out = Returned tt /\ reclaim kind x n mid after
      | Raised e => out = Raised e /\ after = mid
      end.

  Lemma cancel_success kind n w after :
    cancel_build kind n w (Returned tt) after <->
    0 <= n /\ exists x mid, allocate model kind n w x mid /\ reclaim kind x n mid after.
  Proof.
    split.
    - intros ([x|e] & mid & Hcreate & Hout & Hdone); [|discriminate].
      inversion Hcreate; subst. split; [assumption|]. exists x, mid. auto.
    - intros [Hn [x [mid [Hnew Hdone]]]]. exists (Returned x), mid.
      split; [constructor; assumption|auto].
  Qed.

  Lemma cancel_failure kind n w e after :
    cancel_build kind n w (Raised e) after <-> create model kind n w (Raised e) after.
  Proof.
    split.
    - intros ([x|err] & mid & Hcreate & Hout & Hdone); [discriminate|].
      subst mid.
      injection Hout as ->. assumption.
    - intros H. exists (Raised e), after. auto.
  Qed.
End Cancel.
