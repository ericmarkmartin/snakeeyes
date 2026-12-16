From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects OnError.

(* The counted view of a callback keeps an extra multiset of roots.
   The uncounted view keeps every observable effect and the same result.
   Requiring an arbitrary frame [rs] lets us compose steps even when
   the framed occurrences alias the inputs or newly issued references. *)
Section Ledger.
  Context {S A B O E : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation count := (gmultiset Id).
  Implicit Types (before : count) (after : api_result A E -> count)
    (plain : effect S A E) (counted : effect W A E).

  Definition tracks before after plain counted :=
    ∀ s rs out t ts, counted (s,rs ⊎ before) out (t,ts) ↔
      plain s out t ∧ ts = rs ⊎ after out.

  Definition consumes (items : O -> count)
      (release : O -> option E -> S -> S -> Prop)
      (drop : O -> option E -> W -> W -> Prop) :=
    ∀ x err s rs t ts, drop x err (s,rs ⊎ items x) (t,ts) ↔
      release x err s t ∧ ts = rs.

End Ledger.

Section Laws.
  Context {S A B O E : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation count := (gmultiset Id).
  Implicit Types (before : count) (after : api_result A E -> count)
    (plain : effect S A E) (counted : effect W A E).

  Lemma track_frame frame before after plain counted :
    tracks before after plain counted ->
    tracks (frame ⊎ before) (λ out,frame ⊎ after out) plain counted.
  Proof.
    intros Hrule s rs out t ts. by rewrite !assoc Hrule.
  Qed.

  Lemma track_post before after plain counted final :
    tracks before after plain counted ->
    (∀ s out t, plain s out t -> after out = final out) ->
    tracks before final plain counted.
  Proof.
    intros Hrule Heq s rs out t ts. rewrite Hrule. split;
      intros [Hrun Eq]; by rewrite (Heq _ _ _ Hrun) in Eq *.
  Qed.

  Lemma track_step before after (x : A) :
    before = after (Returned x) -> tracks (S:=S) (E:=E) before after (succeed x) (succeed x).
  Proof.
    intros Hrule s rs out t ts. unfold succeed. split.
    - intros [-> [= -> ->]]. by rewrite -Hrule.
    - intros [[-> ->] ->]. by rewrite Hrule.
  Qed.

  Lemma track_chain before after plain counted (next : A -> effect S B E)
      (more : A -> effect W B E) (final : api_result B E -> count) :
    tracks before after plain counted ->
    (∀ x, tracks (after (Returned x)) final (next x) (more x)) ->
    (∀ e, after (Raised e) = final (Raised e)) ->
    tracks before final (chain plain next) (chain counted more).
  Proof.
    intros Hf Hk Herr s rs out t ts. split.
    - intros ([x|e] & [u us] & Hrule & Hrest); apply Hf in Hrule as [Hrule ->].
      + apply Hk in Hrest as [Hnext ->]. split; last done. by exists (Returned x),u.
      + destruct Hrest as [-> [= -> ->]]. split; last by rewrite Herr.
        by exists (Raised e),u.
    - intros [([x|e] & u & Hrule & Hrest) ->].
      + exists (Returned x),(u,rs ⊎ after (Returned x)). split;
          [by apply Hf|by apply Hk].
      + destruct Hrest as [-> ->]. exists (Raised e),(u,rs ⊎ after (Raised e)).
        split; [by apply Hf|by rewrite Herr].
  Qed.

  Variable items : O -> count.
  Variable release : O -> option E -> S -> S -> Prop.
  Variable drop : O -> option E -> W -> W -> Prop.

  Local Lemma track_cleanup_at x before after plain counted s rs out t ts :
    consumes items release drop ->
    (∀ u us, counted (s,rs ⊎ before) out (u,us) ↔
      plain s out u ∧ us = rs ⊎ (after out ⊎ items x)) ->
    cleanup drop x counted (s,rs ⊎ before) out (t,ts) ↔
      cleanup release x plain s out t ∧ ts = rs ⊎ after out.
  Proof.
    intros Hd Hf. split.
    - intros ([u us] & Hrun & Hdrop). apply Hf in Hrun as [Hrun ->].
      rewrite assoc in Hdrop. apply Hd in Hdrop as [Hdrop ->].
      split; last done. by exists u.
    - intros [(u & Hrun & Hdrop) ->].
      exists (u,rs ⊎ (after out ⊎ items x)).
      split; [by apply Hf|rewrite assoc; by apply Hd].
  Qed.

  Lemma track_cleanup x before after plain counted :
    consumes items release drop ->
    tracks before (λ out,after out ⊎ items x) plain counted ->
    tracks before after (cleanup release x plain) (cleanup drop x counted).
  Proof.
    intros Hd Hf s rs out t ts.
    exact (track_cleanup_at x before after plain counted s rs out t ts Hd (Hf s rs out)).
  Qed.

  Lemma track_guard x before after plain counted :
    consumes items release drop ->
    tracks before (λ out,match out with
      | Returned _ => after out
      | Raised _ => after out ⊎ items x
      end) plain counted ->
    tracks before after (on_error release x plain) (on_error drop x counted).
  Proof.
    intros Hd Hf s rs [v|e] t ts; first exact (Hf s rs (Returned v) t ts).
    rewrite !release_failure.
    exact (track_cleanup_at x before after plain counted s rs (Raised e) t ts Hd
      (Hf s rs (Raised e))).
  Qed.

  Lemma consume_all :
    consumes items release drop ->
    consumes (λ xs,fold_right (λ x rs,items x ⊎ rs) ∅ xs)
      (release_all release) (release_all drop).
  Proof.
    intros Hd xs. induction xs as [|x xs IH]; intros err s rs t ts.
    - rewrite /= right_id. split; [by intros [= -> ->]|by intros [-> ->]].
    - cbn [release_all fold_right].
      set counts := fold_right _ _ xs. replace (items x ⊎ counts)
        with (counts ⊎ items x) by multiset_solver.
      rewrite assoc. split.
      + intros ([u us] & Hdrop & Hnext). apply Hd in Hdrop as [Hdrop ->].
        apply IH in Hnext as [Hnext ->]. split; last done. by exists u.
      + intros [(u & Hdrop & Hnext) ->]. exists (u,rs ⊎ counts).
        split; [by apply Hd|by apply IH].
  Qed.
End Laws.
