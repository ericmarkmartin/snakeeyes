From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Loan Publication
  Realization RealizeEffects RealizePublication.

(* A four-argument binding with independent handle and loan types.
   Each argument is lent once and restored even on failure. The
   publication rule transfers a separate reference on success. *)
Section Four.
  Context {Σ : gFunctors} {W E P Q R S A B C D : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable left : P -> A -> iProp Σ.
  Variable second : Q -> B -> iProp Σ.
  Variable third : R -> C -> iProp Σ.
  Variable right : S -> D -> iProp Σ.
  Variable arg1 : A -> iProp Σ.
  Variable arg2 : B -> iProp Σ.
  Variable arg3 : C -> iProp Σ.
  Variable arg4 : D -> iProp Σ.
  Variable read1 : binding Σ P A.
  Variable read2 : binding Σ Q B.
  Variable read3 : binding Σ R C.
  Variable read4 : binding Σ S D.

  Definition receive := pair_resources (pair_resources (pair_resources left second) third) right.
  Definition input := pair_loan (pair_loan (pair_loan arg1 arg2) arg3) arg4.
  Definition decode := pair_binding (pair_binding (pair_binding read1 read2) read3) read4.

  Lemma loan_four :
    loan_spec runtime left arg1 read1 -∗ loan_spec runtime second arg2 read2 -∗
    loan_spec runtime third arg3 read3 -∗ loan_spec runtime right arg4 read4 -∗
    loan_spec runtime receive input decode.
  Proof.
    iIntros "#H1 #H2 #H3 #H4". unfold receive,input,decode.
    iApply (loan_pair with "[] H4"). iApply (loan_pair with "[] H3").
    by iApply (loan_pair with "H1 H2").
  Qed.

  Context {O V K : Type}.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> O -> iProp Σ.
  Local Notation values := (A * B * C * D)%type.
  Variable step : values -> effect W O E.
  Variable operation : binding Σ values (api_result O E).
  Variable publish : binding Σ (api_result O E) V.
  Definition binding_for := loan_binding decode (publish_binding operation publish).
  Definition entry := owned_binding (E:=E) denotes owns binding_for.

  Theorem implement (valid : W -> values -> Prop) :
    loan_spec runtime receive input decode -∗
    loan_operation runtime input hold step operation -∗
    publication_spec runtime hold denotes owns publish -∗
    □ ∀ p q r s a b c d w,⌜valid w (a,b,c,d)⌝ -∗
      left p a -∗ second q b -∗ third r c -∗ right s d -∗ runtime w None -∗
      run_effect runtime entry (p,q,r,s) (step (a,b,c,d)) w (λ _ _,
        left p a ∗ second q b ∗ third r c ∗ right s d).
  Proof.
    iIntros "#Hdecode #Hop #Hpub".
    iPoseProof (publish_loan runtime receive input hold decode denotes owns publish step operation
      with "Hdecode Hpub Hop") as "#H".
    iIntros "!>" (p q r s a b c d w _) "Hp Hq Hr Hs Hw".
    iApply (run_unary runtime receive step entry (p,q,r,s) (a,b,c,d) w
      with "H [Hp Hq Hr Hs] Hw"); first by iFrame.
    iIntros (out t Hrun) "[[[Hp Hq] Hr] Hs] Hw". iExists t. by iFrame.
  Qed.

  Lemma realize : realizable read1 -> realizable read2 -> realizable read3 -> realizable read4 ->
    realizable operation -> realizable publish -> realizable entry.
  Proof.
    intros H1 H2 H3 H4 Hop Hpub. apply realize_owned,realize_loan.
    - apply realize_pair; last done. apply realize_pair; last done. by apply realize_pair.
    - by apply realize_publication.
  Qed.
End Four.
