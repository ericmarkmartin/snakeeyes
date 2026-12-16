From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects.

(* A fresh occurrence is passed to a fallible operation. A successful
   status transfers it directly to the caller. Failure consumes that
   same occurrence with the original error pending. *)
Section Result.
  Context {W O E : Type}.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable obj : O.
  Variable action : effect W unit E.

  Definition return_or_drop : effect W O E := fun w out after =>
    exists status mid, action w status mid /\
      match status with
      | Returned _ => out = Returned obj /\ after = mid
      | Raised e => out = Raised e /\ release obj (Some e) mid after
      end.

  Lemma returned w x after :
    return_or_drop w (Returned x) after <->
    x = obj /\ action w (Returned tt) after.
  Proof.
    split.
    - intros ([[]|e] & mid & Hrun & Heq & Hmid); last discriminate.
      injection Heq as ->. by subst after.
    - intros [-> Hrun]. by exists (Returned tt),after.
  Qed.

  Lemma rejected w e after :
    return_or_drop w (Raised e) after <->
    exists mid, action w (Raised e) mid /\ release obj (Some e) mid after.
  Proof.
    split.
    - intros ([[]|err] & mid & Hrun & Heq & Hdrop); first discriminate.
      injection Heq as ->. by exists mid.
    - intros (mid & Hrun & Hdrop). by exists (Raised e),mid.
  Qed.
End Result.
