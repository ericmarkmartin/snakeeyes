From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectRefinement
  Ledger CacheLedger.

(* A fresh strong lookup after an effectful call. The error is emitted
   only after a clean miss. A lookup failure already owns its error. *)
Section Read.
  Context {W O E : Type}.
  Definition required (probe : effect W (option O) E) missing :=
    chain probe (λ hit,match hit with Some x => succeed x | None => reject missing end).

  Definition run_read (f : EffectProgram.program W (option O) E) report :=
    EffectProgram.bind f (λ hit,match hit with Some x => ret x | None => fail report end).

  Lemma required_ok probe f report :
    implements probe f ->
    implements (required probe (reported report)) (run_read f report).
  Proof. intros H. apply bind_ok; [done|intros [x|]; [apply ret_ok|apply fail_ok]]. Qed.

  Lemma required_refines probe missing read other :
    refines probe read ->
    (∀ s e t,missing s e t -> other s e t) ->
    refines (required probe missing) (required read other).
  Proof.
    intros Hread Hreport. apply refines_chain; first done.
    intros [x|]; [apply refines_same|by apply refines_reject].
  Qed.
End Read.

Section Accounting.
  Context {S : Type} `{Countable Id}.

  Lemma track_required probe missing read other :
    tracks (S:=S) (Id:=Id) ∅ (issued_roots id) probe read ->
    tracks ∅ (issued_roots Some) (reject missing) (reject other) ->
    tracks ∅ (issued_roots Some) (required probe missing) (required read other).
  Proof.
    intros Hread Hreport. apply (track_chain _ (issued_roots id)); [done| |done].
    intros [x|]; [by apply track_step|done].
  Qed.
End Accounting.
