From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Effects BuildPlan.
From SnakeEyes.CAPI Require Import BuildConverter BuildPlan.

(* A typed C converter together with the logical facts supplied for
   this occurrence. Even two calls through identical pointers can have
   separate linear obligations. *)
Record hook (Σ : gFunctors) (W O E : Type) := Hook {
  code : loc;
  data : loc;
  body : effect W O E;
  back : iProp Σ
}.
Arguments Hook {Σ W O E} _ _ _ _.
Arguments code {Σ W O E} _.
Arguments data {Σ W O E} _.
Arguments body {Σ W O E} _.
Arguments back {Σ W O E} _.

Section Hooks.
  Context {Σ : gFunctors} {W O E : Type}.
  Implicit Types h : hook Σ W O E.

  Definition unit_of h : input Σ W O E := Convert OCode (code h) (data h) (body h) (back h).
  Definition pointers h := [val_of_loc (code h);val_of_loc (data h)].
  Definition values hs := flat_map pointers hs.
  Fixpoint sequence (hs : list (hook Σ W O E)) :=
    match hs with [] => EndPlan | h :: rest => Arg (unit_of h) (sequence rest) end.

  Lemma sequence_leaves hs : leaves (sequence hs) = unit_of <$> hs.
  Proof. induction hs as [|h hs IH]; first done. by rewrite /= IH. Qed.
  Lemma sequence_count hs : count (sequence hs) = length hs.
  Proof. induction hs as [|h hs IH]; first done. by rewrite /= IH. Qed.

  Context `{!refinedcG Σ}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Definition ready h := converter runtime owned (code h) (data h) (body h) (back h).

  Lemma inputs receiver hs :
    before runtime receiver owned (sequence hs) ⊣⊢ ([∗ list] h ∈ hs, ready h).
  Proof. by rewrite /before sequence_leaves big_sepL_fmap. Qed.
  Lemma outputs receiver hs :
    after receiver (sequence hs) ⊣⊢ ([∗ list] h ∈ hs, back h).
  Proof. by rewrite /after sequence_leaves big_sepL_fmap. Qed.
End Hooks.
