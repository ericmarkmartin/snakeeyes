From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ImportExecution ByteExecution.
From SnakeEyes.Iris Require Import Contract Effects EffectConsequence OperatorPhase
  ObjectCall Loan Publication ImportExecution ByteExecution.
Require SnakeEyes.Iris.FourLoans.

Section Contract.
  Context {Σ : gFunctors} {W H S O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable optional : S -> option text -> iProp Σ.
  Variable form : ImportExecution.paths.
  Local Notation handles := (S * H * S * S)%type.
  Local Notation result := (api_result O E).

  Definition spec (entry : binding Σ handles result) :=
    (□ ∀ n h src cp key co source cached w,⌜valid w co ∧ allows form source cached⌝ -∗
      bytes n key -∗ receiver h co -∗ optional src source -∗ optional cp cached -∗
      runtime w None -∗ run_effect runtime entry (n,h,src,cp)
        (execute p (key,co,source,cached)) w (λ _ _,
          bytes n key ∗ receiver h co ∗ optional src source ∗ optional cp cached))%I.
End Contract.

Section Projection.
  Context {Σ : gFunctors} {W H S O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable optional : S -> option text -> iProp Σ.
  Variable form : ImportExecution.paths.
  Context {A P : Type}.
  Variable m : execution_model W A O P E.

  Lemma project_equiv entry :
    bytes_spec m runtime receiver bytes optional form entry ⊣⊢
    spec (project m) (suitable m) runtime receiver bytes optional form entry.
  Proof.
    iSplit; iIntros "#H !>" (n h src cp key co orig cached w Hv) "Hn Hh Hp Hc Hw";
      iPoseProof ("H" $! n h src cp key co orig cached w with "[//] Hn Hh Hp Hc Hw") as "Hcall".
    - iApply (run_effect_weaken with "Hcall"). intros r t. apply execute_exact.
    - iApply (run_effect_weaken with "Hcall"). intros r t. apply execute_exact.
  Qed.

  Lemma specialize entry :
    compatible p (project m) ->
    (∀ w co,suitable m w co -> valid w co) ->
    spec p valid runtime receiver bytes optional form entry -∗
    bytes_spec m runtime receiver bytes optional form entry.
  Proof.
    intros Href Hvalid. rewrite project_equiv.
    iIntros "#H !>" (n h src cp key co orig cached w [Hv Ha]) "Hn Hh Hp Hc Hw".
    iApply (run_effect_weaken runtime entry _ _ _ _ _ (refine _ _ _ Href w)).
    iApply ("H" with "[] Hn Hh Hp Hc Hw"). iPureIntro. split; [by apply Hvalid|done].
  Qed.

  Context {V K : Type}.
  Variable payload : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> O -> iProp Σ.
  Variable name_read : binding Σ S text.
  Variable required : binding Σ H O.
  Variable nullable : binding Σ S (option text).
  Variable operation : binding Σ (request O) (api_result O E).
  Variable publish : binding Σ (api_result O E) V.

  Definition binding_for := FourLoans.binding_for name_read required nullable nullable
    operation publish.

  (* The two optional path strings are distinct loans. In particular
     the public arity guard does not require either one to be present. *)
  Theorem implement :
    loan_spec runtime bytes payload name_read -∗
    loan_spec runtime receiver hold required -∗
    loan_spec runtime optional (accepted_ref payload) nullable -∗
    loan_operation runtime (input payload hold) hold (execute p) operation -∗
    publication_spec runtime hold denotes owns publish -∗
    spec p valid runtime receiver bytes optional form (owned_binding denotes owns binding_for).
  Proof.
    iIntros "#Hname #Hone #Hopt #Hop #Hpub".
    iPoseProof (FourLoans.loan_four runtime bytes receiver optional optional payload hold
      (accepted_ref payload) (accepted_ref payload) name_read required nullable nullable
      with "Hname Hone Hopt Hopt") as "#Hdecode".
    iPoseProof (FourLoans.implement runtime bytes receiver optional optional payload hold
      (accepted_ref payload) (accepted_ref payload) name_read required nullable nullable
      hold denotes owns (execute p) operation publish
      (λ w a,valid w (code a) ∧ allows form (path a) (cached a))
      with "Hdecode Hop Hpub") as "H". iExact "H".
  Qed.
End Projection.
