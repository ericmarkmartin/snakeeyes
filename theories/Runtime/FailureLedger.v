From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects OnFailure Ledger.

Section Ledger.
  Context {S A E : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.

  (* A handler can replace the exception. It must return every ordinary
     root, including any other occurrences of the old and new errors. *)
  Definition preserves (handle : E -> S -> E -> S -> Prop)
      (record : E -> W -> E -> W -> Prop) :=
    ∀ e s rs other t more,
      record e (s,rs) other (t,more) ↔ handle e s other t ∧ more = rs.

  Lemma track_failure (action : effect S A E) (call : effect W A E)
      after handle record :
    (∀ e,after (Raised e) = ∅) ->
    tracks ∅ after action call -> preserves handle record ->
    tracks ∅ after (on_failure action handle) (on_failure call record).
  Proof.
    intros Hbad Hcall Hhandle s rs [v|e] t ts.
    - rewrite !on_failure_returned. apply Hcall.
    - rewrite !on_failure_raised Hbad. split.
      + intros (old & [u us] & Hf & Hg).
        apply Hcall in Hf as [Hf ->]. apply Hhandle in Hg as [Hg ->].
        rewrite Hbad. split; [by exists old,u|done].
      + intros [(old & u & Hf & Hg) Heq]. exists old,(u,ts).
        split; [apply Hcall; by rewrite Hbad|by apply Hhandle].
  Qed.
End Ledger.
