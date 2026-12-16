From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  EffectRefinement Ledger CacheLedger.

(* A status call may change the world even when it succeeds. Only its
   unit result is ignored. An error prevents all work in the second call. *)
Section Prefix.
  Context {W A B E : Type}.
  Variable check : effect W unit E.
  Variable body : A -> effect W B E.

  Definition before a := chain check (λ _,body a).

  Lemma before_cases a w out t :
    before a w out t ↔
      (∃ u,check w (Returned tt) u ∧ body a u out t) ∨
      (∃ e,out = Raised e ∧ check w (Raised e) t).
  Proof.
    split.
    - intros ([[]|e] & u & Hc & Hb).
      + left. by exists u.
      + destruct Hb as [-> ->]. right. by exists e.
    - intros [(u & Hc & Hb)|(e & -> & Hc)].
      + by exists (Returned tt), u.
      + by exists (Raised e), t.
  Qed.

  Lemma before_refines check' body' a :
    refines check check' -> refines (body a) (body' a) ->
    refines (before a) (chain check' (λ _ : unit,body' a)).
  Proof. intros Hc Hb. by apply refines_chain. Qed.

  Lemma before_ok first next a :
    implements check first -> implements (body a) next ->
    implements (before a) (EffectProgram.bind first (λ _,next)).
  Proof. intros Hc Hb. by apply bind_ok. Qed.
End Prefix.

Section Counts.
  Context {S A B : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.

  (* A successful status carries no root. Its exception, if any, is
     transferred in precisely the same position as the body's exception. *)
  Lemma track_before (give : B -> option Id)
      check (body : A -> effect S B Id) first (next : A -> effect W B Id) a :
    tracks ∅ (issued_roots (λ _ : unit,None)) check first ->
    tracks ∅ (issued_roots give) (body a) (next a) ->
    tracks ∅ (issued_roots give) (before check body a) (before first next a).
  Proof.
    intros Hc Hb. apply (track_chain _ (issued_roots (λ _ : unit,None)));
      [exact Hc|intros []; exact Hb|done].
  Qed.
End Counts.
