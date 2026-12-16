From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError.

(* Pointwise inclusion preserves the entire final world and exception.
   A deterministic callback can refine a nondeterministic contract. *)
Section Relations.
  Context {W A O E : Type}.
  Implicit Types (first second : effect W A E)
    (drop release : O -> option E -> W -> W -> Prop).

  Definition refines first second :=
    forall w out t, first w out t -> second w out t.
  Definition subrelease drop release :=
    forall x err w t, drop x err w t -> release x err w t.

End Relations.

Section Refinement.
  Context {W A O E : Type}.
  Implicit Types (first second : effect W A E)
    (drop release : O -> option E -> W -> W -> Prop).

  Lemma refines_same first : refines first first.
  Proof. by intros w out t. Qed.

  Lemma refines_reject (f g : W -> E -> W -> Prop) :
    (forall w e t, f w e t -> g w e t) ->
    refines (A:=A) (reject f) (reject g).
  Proof.
    intros H w out t (e & -> & Hf). exists e. split; [done|by apply H].
  Qed.

  Lemma refines_cleanup first second drop release x :
    subrelease drop release -> refines first second ->
    refines (cleanup drop x first) (cleanup release x second).
  Proof.
    intros Hd Hf w out t (u & Ha & Hdrop).
    exists u. split; [by apply Hf|by apply Hd].
  Qed.

  Lemma refines_guard first second drop release x :
    subrelease drop release -> refines first second ->
    refines (on_error drop x first) (on_error release x second).
  Proof.
    intros Hd Hf w [v|e] t; first apply Hf.
    rewrite !release_failure. by apply refines_cleanup.
  Qed.

  Lemma refines_drain drop release :
    subrelease drop release ->
    subrelease (release_all drop) (release_all release).
  Proof.
    intros Hd xs err. induction xs as [|x rest IH]; intros w t; first done.
    intros (u & Hdrop & Hrest). exists u. split; [by apply Hd|by apply IH].
  Qed.
End Refinement.

Lemma refines_chain {W A B E} (first second : effect W A E)
    (use run : A -> effect W B E) :
  refines first second -> (forall x, refines (use x) (run x)) ->
  refines (chain first use) (chain second run).
Proof.
  intros Hf Hu w out t (raw & u & Ha & Hnext).
  exists raw,u. split; first by apply Hf.
  destruct raw as [x|e]; [by apply Hu|done].
Qed.
