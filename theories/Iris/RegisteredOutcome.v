From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects
  CacheProgram Ledger CacheLedger.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Loan
  Realization CountedTransition RegisteredReply PrivateReply.

(* Lift a counted implementation to its public relation once. The same
   implementation gives an exact executable outcome when a deterministic
   runner is available. The caller's loan is independent of both output
   occurrences and the pending exception. *)
Section Outcome.
  Context {S A B : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable borrow : A -> iProp Σ.
  Variable item : B -> option Id.
  Variable output : B -> iProp Σ.
  Variable step : A -> effect S B Id.
  Variable action : A -> effect (world S Id) B Id.
  Variable entry : binding Σ A (api_result B Id).
  Local Notation state := (CountedTransition.counted γ pool η).
  Local Notation public := (private_roots γ pool η).
  Local Notation current := (registered γ pool η).
  Local Notation operation := (loan_operation current borrow output action entry).
  Hypothesis accounting : ∀ a,tracks ∅ (issued_roots item) (step a) (action a).

  (* Output evidence is independent of the optional ordinary root it
     accounts for. A raised result always uses the separate indicator. *)
  Definition returned rs (out : api_result B Id) s :=
    (success_refs output out ∗ state s (register rs (issued item out)) (pending out))%I.

  Lemma run_call a s rs :
    operation -∗ borrow a -∗ state s rs None -∗
    run entry a (λ out, ∃ t, ⌜step a s out t⌝ ∗ borrow a ∗ returned rs out t).
  Proof.
    iIntros "#Hop Ha Hw".
    iPoseProof ("Hop" $! a (s,rs) with "Ha Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as ([t ts] Hcount) "[[Ha Hout] Hw]".
    have Hstep := accounting a s rs out t ts.
    rewrite right_id frame_register in Hstep. apply Hstep in Hcount as [Hcall ->].
    iExists t. by iFrame.
  Qed.

  Lemma hide :
    operation -∗ loan_operation public borrow output step entry.
  Proof.
    iIntros "#Hop !>" (a s) "Ha Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_call a s rs with "Hop Ha Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (t Hcall) "[Ha [Hout Hw]]". iExists t. by iFrame.
  Qed.

  Theorem execute a code s rs out next :
    realizable entry -> implements (step a) code -> code s = (out,next) ->
    operation -∗ borrow a -∗ state s rs None ==∗ borrow a ∗ returned rs out next.
  Proof.
    iIntros (Hreal Hcode Hanswer) "Hop Ha Hw".
    iPoseProof (run_call a s rs with "Hop Ha Hw") as "H".
    iMod (Hreal a _ with "H") as (r) "H".
    iDestruct "H" as (last Hstep) "H".
    apply Hcode in Hstep. rewrite Hanswer in Hstep. by destruct Hstep as [-> ->].
  Qed.
End Outcome.
