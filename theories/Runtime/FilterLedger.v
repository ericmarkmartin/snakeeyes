From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects StatusFilter Ledger CacheLedger.

Section Status.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation give := (issued_roots (λ _ : unit,@None Id)).
  Implicit Types (direct : effect S unit Id) (counted : effect W unit Id).

  Lemma balanced_status direct counted :
    tracks ∅ give direct counted ↔ ∀ s rs out t more,
      counted (s,rs) out (t,more) ↔ direct s out t ∧ more = rs.
  Proof.
    unfold tracks. split; intros Hcall s rs out t more;
      specialize (Hcall s rs out t more); destruct out; simpl in *;
      by rewrite !right_id in Hcall *.
  Qed.

  Lemma track_silence direct counted matches (clear : Id -> S -> S -> Prop)
      (dismiss : Id -> W -> W -> Prop) :
    tracks ∅ give direct counted ->
    (∀ e s rs t more,dismiss e (s,rs) (t,more) ↔ clear e s t ∧ more = rs) ->
    tracks ∅ give (silence matches clear direct) (silence matches dismiss counted).
  Proof.
    rewrite balanced_status. intros Hstep Hclear.
    apply balanced_status. intros s rs [[]|e] t more.
    - rewrite !silenced Hstep. split.
      + intros [[Hyes ->]|(e & [u us] & Hrun & Hmatch & Hc)].
        * by split; first left.
        * apply Hstep in Hrun as [Hr ->]. apply Hclear in Hc as [Hc ->].
          split; last done. right. by exists e,u.
      + intros [[Hyes|(e & u & Hbad & Hmatch & Hc)] ->]; first by left.
        right. exists e,(u,rs). by rewrite Hstep Hclear.
    - rewrite !forwarded Hstep. naive_solver.
  Qed.
End Status.
