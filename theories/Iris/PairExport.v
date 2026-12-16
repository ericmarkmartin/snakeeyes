From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract ObjectCall Loan Publication ScalarLoan
  Realization RealizeEffects RealizePublication.

Section Export.
  Context {Σ : gFunctors} {W A B O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable step : A * B -> effect W O E.
  Variable runner : binding Σ (A * B) (api_result O E).

  Section Handles.
    Context {P Q H V : Type}.
    Variable left : P -> A -> iProp Σ.
    Variable right : Q -> B -> iProp Σ.
    Variable first : A -> iProp Σ.
    Variable second : B -> iProp Σ.
    Variable denotes : V -> option H -> Prop.
    Variable owns : H -> O -> iProp Σ.
    Variable decode : binding Σ P A.
    Variable resolve : binding Σ Q B.
    Variable publish : binding Σ (api_result O E) V.

    Definition call := loan_binding (pair_binding decode resolve) (publish_binding runner publish).
    Definition service := owned_binding (E:=E) denotes owns call.

    (* Both loans are restored independently. Their handles can refer
       to the same storage if the caller can obtain both fractions. *)
    Theorem implement :
      loan_spec runtime left first decode -∗
      loan_spec runtime right second resolve -∗
      publication_spec runtime hold denotes owns publish -∗
      loan_operation runtime (pair_loan first second) hold step runner -∗
      unary_spec runtime (pair_resources left right) step service.
    Proof.
      iIntros "#Hl #Hr #Hp #H".
      iApply (publish_loan runtime (pair_resources left right) (pair_loan first second) hold
        (pair_binding decode resolve) denotes owns publish step runner with "[] Hp H").
      by iApply (loan_pair with "Hl Hr").
    Qed.

    Lemma realize : realizable decode -> realizable resolve -> realizable publish ->
      realizable runner -> realizable service.
    Proof.
      intros Hl Hr Hp Hrun. apply realize_owned,realize_loan.
      - by apply realize_pair.
      - by apply realize_publication.
    Qed.
  End Handles.

  Definition inputs := pair_resources (logical_handle (Σ:=Σ) (O:=A) scalar)
    (logical_handle (O:=B) scalar).
  Definition logical := service (@eq (option O)) (logical_handle hold)
    identity_binding identity_binding publish_logical.

  Theorem logical_ok :
    loan_operation runtime (pair_loan scalar scalar) hold step runner -∗
    unary_spec runtime inputs step logical.
  Proof.
    iIntros "H".
    iApply (implement (logical_handle scalar) (logical_handle scalar) scalar scalar
      (@eq (option O)) (logical_handle hold) identity_binding identity_binding
      publish_logical with "[] [] [] H"); first [iApply logical_loan|iApply logical_publication].
  Qed.

  Lemma realize_logical : realizable runner -> realizable logical.
  Proof.
    intros H. apply realize; [apply realize_identity|apply realize_identity|
      apply RealizePublication.realize_logical|done].
  Qed.
End Export.
