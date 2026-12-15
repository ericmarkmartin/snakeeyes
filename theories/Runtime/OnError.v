From SnakeEyes.Runtime Require Import Result Effects.

(* A temporary becomes part of the result on success. Release it only
   when the remaining work fails, preserving the pending exception. *)
Definition on_error {W A O E} (release : O -> option E -> W -> W -> Prop)
    (obj : O) (action : effect W A E) : effect W A E :=
  fun w out after =>
    match out with
    | Returned _ => action w out after
    | Raised e => exists mid, action w out mid /\ release obj (Some e) mid after
    end.

Section Rules.
  Context {W A O E : Type}.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable action : effect W A E.

  Lemma keep_success x w v after :
    on_error release x action w (Returned v) after <-> action w (Returned v) after.
  Proof. split; intros H; exact H. Qed.

  Lemma release_failure x w e after :
    on_error release x action w (Raised e) after <->
    cleanup release x action w (Raised e) after.
  Proof. split; intros H; exact H. Qed.
End Rules.
