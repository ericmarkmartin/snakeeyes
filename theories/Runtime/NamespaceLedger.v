From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram Ledger CacheLedger
  StageLedger FailureLedger ModuleNamespace.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation give := (issued_roots Some).
  Local Notation status := (issued_roots (λ _ : unit,@None Id)).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.
  Record links := {
    acquisition : ∀ name,tracks ∅ give (acquire p name) (acquire q name);
    dictionary : ∀ s rs obj,field q (s,rs) obj = field p s obj;
    presence : ∀ d,tracks ∅ (issued_roots (λ _ : bool,None)) (has_builtins p d) (has_builtins q d);
    installation : ∀ d,tracks ∅ status (install p d) (install q d);
    retention : ∀ d,tracks ∅ give (retain p d) (retain q d);
    cleanup : ∀ name,preserves (remove p name) (remove q name);
    drop : consumes (λ x,{[+ x +]}) (release p) (release q)
  }.
  Variable Hlink : links.

  Lemma track_ensure d : tracks ∅ status (ensure p d) (ensure q d).
  Proof.
    apply (track_chain _ (issued_roots (λ _ : bool,None))); [apply (presence Hlink)| |done].
    intros [|]; [by apply track_step|apply (installation Hlink)].
  Qed.

  Lemma track_prepare name d :
    tracks ∅ give (guarded p name d) (guarded q name d).
  Proof.
    apply track_failure; [done| |apply (cleanup Hlink)].
    apply (track_chain _ status); [apply track_ensure|intros [];apply (retention Hlink)|done].
  Qed.

  Theorem track_namespace name :
    tracks ∅ give (namespace p name) (namespace q name).
  Proof.
    apply (track_chain _ give); [apply (acquisition Hlink)| |done].
    intros obj. change (give (Returned obj)) with (∅ ⊎ {[+ obj +]} : gmultiset Id).
    rewrite left_id. intros s rs out t more. unfold obtain. rewrite (dictionary Hlink).
    split.
    - intros (d & Hd & Hrelease).
      apply (track_scoped _ _ _ _ _ _ _ (drop Hlink) (track_prepare name d))
        in Hrelease as [Hrelease ->]. split; [by exists d|done].
    - intros [(d & Hd & Hrelease) ->]. exists d. split; first done.
      by apply (track_scoped _ _ _ _ _ _ _ (drop Hlink) (track_prepare name d)).
  Qed.

  Theorem readable_counted : readable p -> readable q.
  Proof.
    intros Hread name obj [s rs] [t more] Hcall.
    pose proof (acquisition Hlink name s rs (Returned obj) t more) as Hstep.
    rewrite right_id in Hstep. apply Hstep in Hcall as [Hcall _].
    rewrite (dictionary Hlink). exact (Hread name obj s t Hcall).
  Qed.
End Accounting.
