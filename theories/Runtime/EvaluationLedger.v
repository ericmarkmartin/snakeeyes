From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects RequiredRead
  DiscardThen CacheProgram Ledger CacheLedger FailureLedger ModuleEvaluation.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation give := (issued_roots Some).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.

  Record links := {
    eval_step : ∀ a,tracks ∅ give (evaluate p a) (evaluate q a);
    cleanup : ∀ name,preserves (remove p name) (remove q name);
    find : ∀ name,tracks ∅ (issued_roots id) (read p name) (read q name);
    absent : ∀ name,tracks ∅ give (reject (missing p name)) (reject (missing q name));
    drop : consumes (λ x,{[+ x +]}) (release p) (release q)
  }.

  Theorem track_execute a :
    links -> tracks ∅ give (execute p a) (execute q a).
  Proof.
    intros Hok. apply track_after.
    - apply track_failure; [done|apply (eval_step Hok)|apply (cleanup Hok)].
    - apply (drop Hok).
    - apply track_required; [apply (find Hok)|apply (absent Hok)].
  Qed.
End Accounting.
