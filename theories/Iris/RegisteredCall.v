From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects
  CacheProgram Ledger CacheLedger.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Loan Publication
  ObjectCall Realization CountedTransition RegisteredReply RegisteredResult PrivateReply.
Require SnakeEyes.Iris.RegisteredOutcome.

(* Lift a counted implementation to its public relation once. The same
   implementation gives an exact executable outcome when a deterministic
   runner is available. The caller's loan is independent of both output
   occurrences and the pending exception. *)
Section Call.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable borrow : A -> iProp Σ.
  Variable step : A -> effect S Id Id.
  Variable action : A -> effect (world S Id) Id Id.
  Variable entry : binding Σ A (api_result Id Id).
  Local Notation state := (CountedTransition.counted γ pool η).
  Local Notation hold := (root γ).
  Local Notation public := (private_roots γ pool η).
  Local Notation current := (registered γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation operation := (loan_operation current borrow hold action entry).
  Hypothesis accounting : ∀ a,tracks ∅ (issued_roots Some) (step a) (action a).

  Lemma run_call a s rs :
    operation -∗ borrow a -∗ state s rs None -∗
    run entry a (λ out, ∃ t, ⌜step a s out t⌝ ∗ borrow a ∗ result rs out t).
  Proof.
    exact (RegisteredOutcome.run_call γ pool η borrow Some hold step action entry
      accounting a s rs).
  Qed.

  Lemma hide :
    operation -∗ loan_operation public borrow hold step entry.
  Proof.
    exact (RegisteredOutcome.hide γ pool η borrow Some hold step action entry accounting).
  Qed.

  Theorem publish {Hnd V K} receive (resolve : binding Σ Hnd A)
      (denotes : V -> option K -> Prop) owns (give : binding Σ (api_result Id Id) V) :
    operation -∗
    loan_spec public receive borrow resolve -∗
    publication_spec public hold denotes owns give -∗
    unary_spec public receive step
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry give))).
  Proof.
    iIntros "Hops Hresolve Hgive".
    iApply (publish_loan public receive borrow hold resolve denotes owns give
      _ entry with "Hresolve Hgive [Hops]"). by iApply (hide with "Hops").
  Qed.

  Theorem execute a code s rs out next :
    realizable entry -> implements (step a) code -> code s = (out,next) ->
    operation -∗ borrow a -∗ state s rs None ==∗ borrow a ∗ result rs out next.
  Proof.
    exact (RegisteredOutcome.execute γ pool η borrow Some hold step action entry
      accounting a code s rs out next).
  Qed.
End Call.
