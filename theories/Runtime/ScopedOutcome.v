From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects ScopedCall.

Section Outcomes.
  Context {W A B E : Type}.
  Variable make : effect W A E.
  Variable use : A -> effect W B E.
  Variable drop : A -> option E -> W -> W -> Prop.
  Local Notation call := (scoped make use drop).

  Lemma success w x t :
    call w (Returned x) t ↔
    ∃ y u v,make w (Returned y) u ∧ use y u (Returned x) v ∧ drop y None v t.
  Proof.
    rewrite /scoped chain_returned. split.
    - intros (y & u & Hc & v & Hrun & Hd). by exists y,u,v.
    - intros (y & u & v & Hc & Hrun & Hd). exists y,u. split; first done. by exists v.
  Qed.

  (* The release can have further effects. Its entry world and pending
     exception are exactly the ones left by the failing second call. *)
  Lemma failure w e t :
    call w (Raised e) t ↔ make w (Raised e) t ∨
    ∃ y u v,make w (Returned y) u ∧ use y u (Raised e) v ∧ drop y (Some e) v t.
  Proof.
    rewrite /scoped chain_raised. split.
    - intros [H| (y & u & Hc & v & Hrun & Hd)]; [by left|right;by exists y,u,v].
    - intros [H| (y & u & v & Hc & Hrun & Hd)]; first by left.
      right. exists y,u. split; first done. by exists v.
  Qed.
End Outcomes.
