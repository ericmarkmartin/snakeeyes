From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Weakrefs.

Section Capture.
  Context {W O E : Type}.
  Variable model : weak_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition unobserved k obj := make_weak model k obj None.

  (* Lock a just-created weak reference and drop it. The strong owner
     for the original receiver is kept throughout the transaction. *)
  Definition capture k obj : effect W O E :=
    chain (unobserved k obj)
      (fun ref => cleanup release ref (succeed obj)).

  Lemma capture_success k obj w y after :
    capture k obj w (Returned y) after <->
    y = obj /\ exists ref mid, make_weak model k obj None w (Returned ref) mid /\
      release ref None mid after.
  Proof.
    rewrite /capture chain_returned. split.
    - intros (ref & mid & Hnew & u & [Heq Hu] & Hdrop).
      injection Heq as ->. subst u. split; first done. by exists ref, mid.
    - intros [-> (ref & mid & Hnew & Hdrop)].
      exists ref, mid. split; first done. exists mid. by repeat split.
  Qed.

  Lemma capture_failure k obj w e after :
    capture k obj w (Raised e) after <-> make_weak model k obj None w (Raised e) after.
  Proof.
    rewrite /capture chain_raised. split; last by left.
    intros [H|(_ & _ & _ & _ & [H _] & _)]; [done|discriminate].
  Qed.
End Capture.
