From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects Lookup.

(* A present value is consumed before success. A missing value and
   a failed lookup follow the read-only indicator path. *)
Section Outcome.
  Context {W O E : Type}.
  Local Notation result := (api_result (option O) E).

  Definition presence_result (out : result) : api_result bool E :=
    match out with
    | Returned (Some _) => Returned true
    | Returned None => Returned false
    | Raised e => Raised e
    end.

  Definition after_result (release : O -> W -> W -> Prop) (out : result) w after :=
    match out with Returned (Some x) => release x w after | _ => after = w end.

  Lemma presence_pending (out : result) :
    pending (presence_result out) = pending out.
  Proof. by destruct out as [[x|]|e]. Qed.

  Lemma presence_code (out : result) :
    encode_result (λ b : bool, if b then 1%Z else 0%Z) (-1)%Z (presence_result out) =
      (optional_status out,pending out).
  Proof. by destruct out as [[x|]|e]. Qed.

  Lemma preserve_result (out : result) w after :
    after_result (λ _ a b, b = a) out w after <-> after = (w : W).
  Proof. by destruct out as [[x|]|e]. Qed.

  (* This is the propagating presence operation of the public lookup
     model, including the finalizer effects on the present branch. *)
  Theorem checked_presence (m : lookup_model W O E) (action : result -> W -> Prop) out after :
    check_optional m action Propagate out after <->
    ∃ r mid, action r mid ∧ out = presence_result r ∧ after_result (discard_value m) r mid after.
  Proof.
    split.
    - intros H. inversion H; subst.
      + eexists (Returned (Some _)), _. split; first eassumption. by split.
      + eexists (Returned None), _. split; first eassumption. by split.
      + eexists (Raised _), _. split; first eassumption. by split.
      + discriminate.
    - intros ([[x|]|e] & mid & Hrun & -> & Hafter).
      + by eapply Present; eassumption.
      + simpl in Hafter. subst. by apply Absent.
      + simpl in Hafter. subst. by apply Propagated.
  Qed.
End Outcome.
