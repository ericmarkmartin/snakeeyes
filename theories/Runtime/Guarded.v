From Stdlib Require Import ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Recursion.

Definition with_guard {W A E} (enter : effect W unit E)
    (leave : option E -> W -> W -> Prop) (body : effect W A E) :=
  chain enter (fun _ => cleanup (fun _ : unit => leave) tt body).

(* A body can change the object heap and the Python recursion limit.
   Only the depth that identifies the outstanding guard must match. *)
Definition balanced_by {W A E D} (depth : W -> D) (body : effect W A E) :=
  forall start out after, body start out after -> depth start = depth after.

Section Calls.
  Context {W A E : Type}.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable location : text.
  Definition resume_call (_ : option E) (s after : call_state W) := after = leave_call s.

  Definition guarded_call (body : effect (call_state W) A E) :=
    with_guard (enter_call overflow location) resume_call body.

  Lemma preserves_budget body :
    balanced_by c_left body -> balanced_by c_left (guarded_call body).
  Proof.
    intros Hbody s out after [[[]|e] [mid [Henter Hnext]]].
    - destruct (entered _ _ _ _ Henter) as [_ [Hbudget _]].
      destruct Hnext as (last & Hcall & ->).
      specialize (Hbody _ _ _ Hcall). rewrite /leave_call /shift_c /=. lia.
    - destruct Hnext as [-> ->]. rewrite /enter_call in Henter.
      destruct (Z.ltb (c_left s) 0) in Henter; last by destruct Henter as [Hbad _].
      by destruct Henter as (err & w & _ & _ & ->).
  Qed.

  Lemma refused_body body s out after :
    (c_left s < 0)%Z -> guarded_call body s out after ->
    exists e, out = Raised e /\ enter_call overflow location s (Raised e) after.
  Proof.
    intros Hdepth [[[]|e] [mid [Henter Hnext]]].
    - pose proof (entered _ _ _ _ Henter) as [Hbound _]. lia.
    - destruct Hnext as [-> ->]. by exists e.
  Qed.

  Lemma empty_body s out after :
    with_guard (enter_call overflow location) resume_call (succeed tt) s out after <->
    call_guard overflow location s out after.
  Proof.
    split.
    - intros [[[]|e] [mid [Henter Hnext]]].
      + destruct Hnext as (last & [-> ->] & Hleave). by exists mid.
      + destruct Hnext as [-> ->]. by exists mid.
    - intros (mid & Henter & Hleave). exists out, mid. split; first done.
      destruct out as [[]|e]; [by exists mid|done].
  Qed.
End Calls.
