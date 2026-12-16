From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects SourceLine EffectRefinement
  ExceptionFilter Ledger CacheLedger.

(* A best-effort operation catches every exception. The next action
   runs in the world after clearing the old indicator. *)
Definition suppress {W A E} (clear : E -> W -> W -> Prop) (action : effect W A E) :=
  catch_missing (λ _,true) clear action.

Section Suppress.
  Context {W A E : Type}.
  Variable clear : E -> W -> W -> Prop.
  Variable action : effect W A E.

  Lemma quiet_iff s out t :
    suppress clear action s out t ↔ ∃ seen,out = Returned seen ∧ quiet clear action s seen t.
  Proof.
    destruct out as [[x|]|e].
    - rewrite /suppress capture_found. split; first by exists (Some x).
      by intros (seen & [= <-] & H).
    - rewrite /suppress capture_absent. split.
      + intros (e & u & Hbad & _ & Hclear). exists None. split; first done. by exists e,u.
      + intros (seen & [= <-] & e & u & Hbad & Hclear). by exists e,u.
    - rewrite /suppress capture_error.
      split; [by intros [_ H]|by intros (seen & H & _)].
  Qed.

  Lemma refines_suppress clear' action' :
    (∀ e s t,clear e s t -> clear' e s t) -> refines action action' ->
    refines (suppress clear action) (suppress clear' action').
  Proof.
    intros Hclear Hrun s [[x|]|e] t; unfold suppress.
    - rewrite !capture_found. apply Hrun.
    - rewrite !capture_absent. intros (e & u & Hbad & _ & Hc).
      exists e,u. split; [by apply Hrun|split; [done|by apply Hclear]].
    - rewrite !capture_error. by intros [_ H].
  Qed.
End Suppress.

Section Ledger.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.

  Lemma track_catch (test : Id -> bool) (clear : Id -> S -> S -> Prop)
      (dismiss : Id -> W -> W -> Prop) plain counted :
    (∀ e s rs t more,dismiss e (s,rs) (t,more) ↔ clear e s t ∧ more = rs) ->
    tracks ∅ (issued_roots Some) plain counted ->
    tracks ∅ (issued_roots id) (catch_missing test clear plain)
      (catch_missing test dismiss counted).
  Proof.
    intros Hclear Hstep s rs [[x|]|e] t more.
    - rewrite !capture_found. apply Hstep.
    - rewrite !capture_absent. split.
      + intros (e & [u us] & Hbad & Htest & Hd).
        apply Hstep in Hbad as [Hbad ->]. apply Hclear in Hd as [Hd ->].
        split; last done. by exists e,u.
      + intros [(e & u & Hbad & Htest & Hd) ->].
        exists e,(u,rs ⊎ issued_roots Some (Raised e)). split; [by apply Hstep|].
        split; first done. by apply Hclear.
    - rewrite !capture_error Hstep. naive_solver.
  Qed.

  Lemma track_optional (plain : effect S Id Id) counted :
    tracks (S:=S) ∅ (issued_roots Some) plain counted ->
    tracks ∅ (issued_roots id) (optional_result plain) (optional_result counted).
  Proof.
    intros Hstep. apply (track_chain _ (issued_roots Some)); [done| |done].
    intros x. by apply track_step.
  Qed.
End Ledger.
