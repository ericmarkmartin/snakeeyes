From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.

(* Item, attribute and descriptor mutations all pass two explicit
   arguments to their setter and one to their deleter. A Python None
   value is still an argument. Only an absent pointer requests deletion. *)
Section Changes.
  Context {W O E : Type}.
  Variable set delete : O -> list O -> effect W O E.
  Variable drop : O -> option E -> W -> W -> Prop.

  Definition change_call (value : option O) x key :=
    match value with
    | Some v => set x [key;v]
    | None => delete x [key]
    end.

  Definition discard_result value : effect W unit E :=
    λ w out after, out = Returned tt /\ drop value None w after.

  Definition change_status value x key :=
    chain (change_call value x key) discard_result.

  Lemma change_succeeded value x key w after :
    change_status value x key w (Returned tt) after <->
    exists result mid, change_call value x key w (Returned result) mid /\
      drop result None mid after.
  Proof.
    rewrite /change_status chain_returned /discard_result. split.
    - intros (v & mid & Hcall & _ & Hrelease). by exists v, mid.
    - intros (v & mid & Hcall & Hrelease). by exists v, mid.
  Qed.

  Lemma change_failed value x key w e after :
    change_status value x key w (Raised e) after <->
    change_call value x key w (Raised e) after.
  Proof.
    rewrite /change_status chain_raised. split; last by left.
    intros [Hcall|(v & mid & _ & Heq & _)]; first done. discriminate.
  Qed.
End Changes.
