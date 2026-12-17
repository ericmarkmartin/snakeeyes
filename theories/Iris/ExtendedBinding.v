From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation ExtendedStages.
From SnakeEyes.Iris Require Import Contract Reference Loan OperatorPhase
  OptionalPublication OptionalExport GuardedUnary EncodedResult Evaluation.

Section Arguments.
  Context {Σ : gFunctors} {W A O E H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : H -> environment O -> parameters O -> iProp Σ.

  Definition receive h (x : request O) := input h x.1 x.2.
  Definition condition (m : evaluator W A O E) maximum w (x : request O) :=
    valid m w x.1 x.2 ∧ safe_counts maximum x.2.

  Variable reference : option O -> V -> iProp Σ.
  Definition result (out : api_result (option O) E) :=
    reference (encode_result id None out).1.

  Definition spec (p : profile W A O E) required entry :=
    guarded_unary runtime receive required (evaluate p) (logical result entry).

  (* The code layout and signed count checks stay in the precondition.
     Both null outcomes retain their own pending-indicator protocol. *)
  Theorem projection (m : evaluator W A O E) maximum entry :
    extended_spec m runtime input maximum reference entry ⊣⊢
      spec (ExtendedStages.project m) (condition m maximum) entry.
  Proof.
    rewrite /spec (GuardedUnary.equiv runtime receive (condition m maximum)
      (evaluate (ExtendedStages.project m)) (λ x,eval_extended m x.1 x.2)
      (logical result entry) (λ w x _ r t,ExtendedStages.agrees m x.1 x.2 w r t)).
    rewrite guarded_equiv. iSplit.
    - iIntros "#H !>" (h [env p] w Hv) "Hx Hw".
      by iApply ("H" $! h env p w with "[//] Hx Hw").
    - iIntros "#H !>" (h env p w Hv) "Hx Hw".
      by iApply ("H" $! h (env,p) w with "[//] Hx Hw").
  Qed.

  Lemma refine (p q : profile W A O E) required valid entry :
    (∀ w x,required w x -> valid w x) ->
    (∀ w x,required w x -> ∀ out t,evaluate p x w out t -> evaluate q x w out t) ->
    spec p valid entry -∗ spec q required entry.
  Proof. intros Hvalid Hstep. by iApply GuardedUnary.refine. Qed.
End Arguments.

Section Export.
  Context {Σ : gFunctors} {W A O E H V K : Type}.
  Variable p : profile W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : H -> environment O -> parameters O -> iProp Σ.
  Variable borrow : request O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> O -> iProp Σ.
  Local Notation caller := (receive input).
  Local Notation ref := (optional_owned denotes owns).

  Theorem publish required resolve entry give :
    loan_spec runtime caller borrow resolve -∗
    loan_operation runtime borrow (accepted_ref hold) (evaluate p) entry -∗
    optional_publication_spec runtime hold denotes owns give -∗
    spec runtime input ref p required (optional_export resolve entry give).
  Proof.
    iIntros "#Hloan #Hcall #Hpub". rewrite /spec guarded_equiv.
    iPoseProof (publish_optional_loan runtime caller borrow hold denotes owns
      (evaluate p) resolve entry give with "Hloan Hcall Hpub") as "#H".
    iIntros "!>" (h x w _) "Hx Hw". by iApply ("H" with "Hx Hw").
  Qed.
End Export.
