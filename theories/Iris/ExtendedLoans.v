From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Evaluation ExtendedStages ExtendedArguments.
From SnakeEyes.Iris Require Import Contract OperatorPhase Loan LoanList LoanShape
  Realization RealizePublication ExtendedInputs.

(* A binding chooses representations for individual handles, nullable
   handles, and blocks of handles. Counts and memory reads remain at
   that boundary. *)
Definition bundle (H L B : Type) := (H * H * L * (B * B * B) * (L * L))%type.

Section Inputs.
  Context {Σ : gFunctors} {W E H L B Arg O : Type}.
  Variable prepare : Arg -> bundle H L B.
  Variable resolve : binding Σ H O.
  Variable optional : binding Σ L (option O).
  Variable block : binding Σ B (list O).

  Definition fields :=
    pair_binding (pair_binding (pair_binding (pair_binding resolve resolve) optional)
      (pair_binding (pair_binding block block) block)) (pair_binding optional optional).
  Definition entry := LoanShape.decode prepare assemble fields.

  Lemma realize : realizable resolve -> realizable optional -> realizable block ->
    realizable entry.
  Proof.
    intros Hr Ho Hb. apply LoanShape.realize. unfold fields. repeat first [done|apply realize_pair].
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable receive : H -> O -> iProp Σ.
  Variable nullable : L -> option O -> iProp Σ.
  Variable array : B -> list O -> iProp Σ.
  Local Notation single := (accepted_ref hold).
  Local Notation many := (list_borrowed hold).

  Definition raw_with (pos keys defs : B -> list O -> iProp Σ) :=
    pair_resources (pair_resources (pair_resources (pair_resources receive receive) nullable)
      (pair_resources (pair_resources pos keys) defs)) (pair_resources nullable nullable).

  Definition raw := raw_with array array array.

  Definition parts :=
    pair_loan (pair_loan (pair_loan (pair_loan hold hold) single)
      (pair_loan (pair_loan many many) many)) (pair_loan single single).

  Lemma layout x : resources hold x ⊣⊢ parts (flatten x).
  Proof.
    iSplit.
    - iIntros "((Ha & Hb & Hc) & Hpos & Hkw & Hdefs & Hkd & Hcl)". by iFrame.
    - iIntros "[[[[Ha Hb] Hc] [[Hpos Hkw] Hdefs]] [Hkd Hcl]]". by iFrame.
  Qed.

  (* Distinct array predicates allow independent storage permissions
     for arguments, interleaved keywords and positional defaults. *)
  Theorem implement_with (pos keys defs : B -> list O -> iProp Σ)
      (caller : Arg -> request O -> iProp Σ) (valid : Arg -> request O -> Prop) :
    (∀ h x,caller h x ⊣⊢ ⌜valid h x⌝ ∗ raw_with pos keys defs (prepare h) (flatten x)) ->
    loan_spec runtime receive hold resolve -∗
    loan_spec runtime nullable single optional -∗
    loan_spec runtime pos many block -∗ loan_spec runtime keys many block -∗
    loan_spec runtime defs many block -∗ loan_spec runtime caller (resources hold) entry.
  Proof.
    intros Hcaller. iIntros "#Hresolve #Hoptional #Hpos #Hkeys #Hdefs".
    iApply (reshape prepare assemble fields runtime caller (resources hold)
      (raw_with pos keys defs) parts flatten valid roundtrip Hcaller layout).
    unfold fields,raw_with,parts.
    repeat first [iExact "Hresolve"|iExact "Hoptional"|iExact "Hpos"|iExact "Hkeys"|
                  iExact "Hdefs"|iApply loan_pair].
  Qed.

  Theorem implement (caller : Arg -> request O -> iProp Σ) (valid : Arg -> request O -> Prop) :
    (∀ h x,caller h x ⊣⊢ ⌜valid h x⌝ ∗ raw (prepare h) (flatten x)) ->
    loan_spec runtime receive hold resolve -∗
    loan_spec runtime nullable single optional -∗
    loan_spec runtime array many block -∗
    loan_spec runtime caller (resources hold) entry.
  Proof.
    intros Hcaller. iIntros "Hresolve Hoptional #Hblock".
    by iApply (implement_with array array array caller valid Hcaller
      with "Hresolve Hoptional Hblock Hblock Hblock").
  Qed.
End Inputs.
