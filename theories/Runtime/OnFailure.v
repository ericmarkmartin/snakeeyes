From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram EffectRefinement.

(* On failure a cleanup can replace the exception. Successful values and
   the world immediately after a successful action are left untouched. *)
Definition on_failure {W X E} (action : effect W X E)
    (recover : E -> W -> E -> W -> Prop) : effect W X E := fun w out after =>
  exists result mid, action w result mid /\
    match result with
    | Returned x => out = Returned x /\ after = mid
    | Raised original => exists e, out = Raised e /\ recover original mid e after
    end.

Lemma on_failure_returned {W X E} (action : effect W X E) recover w x after :
  on_failure action recover w (Returned x) after <-> action w (Returned x) after.
Proof.
  split.
  - intros ([y|e] & mid & Hrun & H); last by destruct H as (ex & H & _); discriminate.
    destruct H as [H ->]. injection H as ->. done.
  - intros H. exists (Returned x), after. auto.
Qed.

Section Recovery.
  Context {W A E : Type}.
  Variable action : effect W A E.
  Variable recover : E -> W -> E -> W -> Prop.

  Lemma on_failure_raised s e t :
    on_failure action recover s (Raised e) t <->
      exists old u, action s (Raised old) u /\ recover old u e t.
  Proof.
    split.
    - intros ([v|old] & u & Hrun & H); first by destruct H as [H _]; discriminate.
      destruct H as (other & [= <-] & H). by exists old,u.
    - intros (old & u & Hrun & H). exists (Raised old),u. split; first done.
      by exists e.
  Qed.

End Recovery.

Section Runner.
  Context {W A E : Type}.
  Variable action : effect W A E.
  Variable recover : E -> W -> E -> W -> Prop.

  Lemma refines_failure action' recover' :
    refines action action' ->
    (forall old s e t,recover old s e t -> recover' old s e t) ->
    refines (on_failure action recover) (on_failure action' recover').
  Proof.
    intros Hrun Hrec s [x|e] t.
    - rewrite !on_failure_returned. by apply Hrun.
    - rewrite !on_failure_raised. intros (old & u & H & Hr).
      exists old,u. split; [by apply Hrun|by apply Hrec].
  Qed.

  Definition run_failure (f : program W A E) (g : E -> W -> E * W) :
      program W A E := fun s =>
    match f s with
    | (Returned v,t) => (Returned v,t)
    | (Raised old,t) => (Raised (g old t).1,(g old t).2)
    end.

  Lemma failure_ok f g :
    implements action f ->
    (forall old s e t, recover old s e t <-> reported (g old) s e t) ->
    implements (on_failure action recover) (run_failure f g).
  Proof.
    intros Hf Hg s out t. unfold run_failure.
    have Hstep := Hf s. destruct (f s) as [[x|old] u]; simpl in Hstep.
    - split.
      + intros (r & w & Hr & H). by apply Hstep in Hr as [-> ->].
      + intros [-> ->]. exists (Returned x),u. split; [by apply Hstep|done].
    - split.
      + intros (r & w & Hr & H). apply Hstep in Hr as [-> ->].
        destruct H as (e & -> & H). apply Hg in H as [-> ->]. done.
      + intros [-> ->]. exists (Raised old),u. split; first by apply Hstep.
        exists (g old u).1. split; [done|by apply Hg].
  Qed.
End Runner.
