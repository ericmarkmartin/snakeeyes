From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract ObjectCall OptionalObject Loan Ownership GraphRead.

(* Some logical bindings implement a total operation purely by taking
   projections and updating ghost resources. For those bindings we can
   eliminate a successful proof of [run] to recover an actual witness
   and its postcondition. An arbitrary language WP need not have this
   property, e.g. a diverging call under partial correctness. *)
Definition realizable {Σ A B} (entry : binding Σ A B) :=
  ∀ a Φ, run entry a Φ ==∗ ∃ b, Φ b.

Section Composition.
  Context {Σ : gFunctors} {A B C : Type}.

  Lemma realize_loan (first : binding Σ A B) (second : binding Σ B C) :
    realizable first -> realizable second -> realizable (loan_binding first second).
  Proof.
    iIntros (Hfirst Hsecond a Φ) "H".
    iMod (Hfirst a _ with "H") as (b) "H". by iApply Hsecond.
  Qed.

  Lemma realize_acquire (first : binding Σ A B) (second : binding Σ B B) :
    realizable first -> realizable second -> realizable (acquire first second).
  Proof.
    iIntros (Hfirst Hsecond a Φ) "H".
    iMod (Hfirst a _ with "H") as (b) "H". by iApply Hsecond.
  Qed.

  Context {O E : Type}.
  Variable denotes : B -> option C -> Prop.
  Variable owns : C -> O -> iProp Σ.

  Lemma realize_owned (entry : binding Σ A B) :
    realizable entry -> realizable (owned_binding (E := E) denotes owns entry).
  Proof.
    iIntros (Hentry a Φ) "H". iMod (Hentry a _ with "H") as (v) "H".
    iDestruct "H" as (out) "[_ H]". by iExists out.
  Qed.
End Composition.

Lemma realize_read `{Countable Id, !objectsG Σ Id} {A B : Type}
    γ (project : object_heap Id -> A -> option B) :
  realizable (graph_read γ project).
Proof.
  iIntros (a Φ) "H". iDestruct "H" as (h rs b) "(Hs & _ & Hk)".
  iModIntro. iExists b. by iApply "Hk".
Qed.
