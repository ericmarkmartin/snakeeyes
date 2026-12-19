From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Evaluation
  Ledger CacheLedger CacheProgram HookFetch RequiredRead RequiredLedger
  ExtendedStages ExtendedLedger ExtendedProgram CheckedEvaluation.

Section Accounting.
  Context {S A : Type} `{Countable Id}.
  Variable p : profile S A Id Id.
  Variable q : profile (world S Id) A Id Id.
  Variable missing : S -> Id -> S -> Prop.
  Variable report : world S Id -> Id -> world S Id -> Prop.

  (* The report may itself run code. It must preserve the ordinary
     ledger and explain its final state and actual pending exception. *)
  Theorem track x :
    links p q ->
    tracks ∅ (issued_roots Some) (reject missing) (reject report) ->
    tracks ∅ (issued_roots Some) (staged missing p x) (staged report q x).
  Proof. intros Hlink Herr. apply track_required; [by apply track_evaluate|done]. Qed.
End Accounting.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable diagnose : S -> Id * S.
  Local Notation base := (ExtendedProgram.run c).
  Local Notation account := (ExtendedLedger.track_evaluate
    (ExtendedProgram.public c) (ExtendedProgram.counted c) (linked c)).
  Definition public := staged (reported diagnose) (ExtendedProgram.public c).
  Definition counted :=
    staged (reported (counted_error diagnose)) (ExtendedProgram.counted c).
  Definition run x := run_read (base x) diagnose.

  Theorem run_ok x : implements (public x) (run x).
  Proof. apply required_ok,ExtendedProgram.run_ok. Qed.

  Theorem exact x s rs out t :
    run x s = (out,t) ->
    ∀ r u,counted x (s,rs) r u ↔ r = out ∧ u = (t,register rs (issued Some out)).
  Proof.
    apply (RequiredLedger.exact _ _ diagnose (account x) _ s rs out t
      (ExtendedProgram.run_ok c x)).
  Qed.

  Theorem roots x s rs out u :
    counted x (s,rs) out u -> u.2 = register rs (issued id (base x s).1).
  Proof.
    exact (expected _ _ diagnose (account x) _ s rs out u (ExtendedProgram.run_ok c x)).
  Qed.

  Lemma run_result x s out t :
    base x s = (out,t) ->
    run x s = match out with
      | Returned (Some y) => (Returned y,t)
      | Returned None => (Raised (diagnose t).1,(diagnose t).2)
      | Raised e => (Raised e,t)
      end.
  Proof. intros Hbase. rewrite /run /run_read /EffectProgram.bind Hbase. by destruct out as [[y|]|e]. Qed.
End Program.
