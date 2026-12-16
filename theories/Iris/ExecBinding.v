From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ImportExecution ModuleMetadata.
From SnakeEyes.Iris Require Import Contract Effects EffectConsequence OperatorPhase
  ObjectCall Loan Publication ImportExecution ModuleMetadata.
Require SnakeEyes.Iris.FourLoans.

Section Specification.
  Context {Σ : gFunctors} {W H O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Local Notation handles := (H * H * H * H)%type.
  Local Notation result := (api_result O E).

  Definition spec (entry : binding Σ handles result) :=
    (□ ∀ n h src cp key co source cached w,⌜valid w co⌝ -∗
      receiver n key -∗ receiver h co -∗ optional src source -∗ optional cp cached -∗
      runtime w None -∗ run_effect runtime entry (n,h,src,cp)
        (execute p (key,co,source,cached)) w (λ _ _,
          receiver n key ∗ receiver h co ∗ optional src source ∗ optional cp cached))%I.

End Specification.

Section Contract.
  Context {Σ : gFunctors} {W H O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Local Notation handles := (H * H * H * H)%type.
  Local Notation result := (api_result O E).

  Context {A P : Type}.
  Variable m : execution_model W A O P E.

  Lemma project_equiv entry :
    object_spec m runtime receiver optional entry ⊣⊢
    spec (project m) (suitable m) runtime receiver optional entry.
  Proof.
    iSplit; iIntros "#H !>" (n h src cp key co orig cached w Hv) "Hn Hh Hp Hc Hw";
      iPoseProof ("H" $! n h src cp key co orig cached w with "[//] Hn Hh Hp Hc Hw") as "Hcall";
      rewrite execute_exact //; done.
  Qed.

  Lemma specialize entry :
    compatible p (project m) ->
    (∀ w co,suitable m w co -> valid w co) ->
    spec p valid runtime receiver optional entry -∗ object_spec m runtime receiver optional entry.
  Proof.
    intros Href Hvalid. rewrite project_equiv.
    iIntros "#H !>" (n h src cp key co orig cached w Hv) "Hn Hh Hp Hc Hw".
    iApply (run_effect_weaken runtime entry _ _ _ _ _ (refine _ _ _ Href w)).
    iApply ("H" with "[] Hn Hh Hp Hc Hw"). by iPureIntro; apply Hvalid.
  Qed.

  Context {V K : Type}.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> O -> iProp Σ.
  Variable required : binding Σ H O.
  Variable nullable : binding Σ H (option O).
  Variable operation : binding Σ (request O) result.
  Variable publish : binding Σ result V.

  Definition receive := FourLoans.receive receiver receiver optional optional.
  Definition decode := FourLoans.decode required required nullable nullable.
  Definition binding_for := FourLoans.binding_for required required nullable nullable
    operation publish.

  Lemma decode_ok :
    loan_spec runtime receiver hold required -∗
    loan_spec runtime optional (accepted_ref hold) nullable -∗
    loan_spec runtime receive (input hold) decode.
  Proof.
    iIntros "#Hone #Hopt".
    iApply (FourLoans.loan_four runtime receiver receiver optional optional hold hold
      (accepted_ref hold) (accepted_ref hold) required required nullable nullable
      with "Hone Hone Hopt Hopt").
  Qed.

  (* Four borrowed C handles, including two optional paths. The newly
     owned return is independent even when it aliases any of them. *)
  Theorem implement :
    loan_spec runtime receiver hold required -∗
    loan_spec runtime optional (accepted_ref hold) nullable -∗
    loan_operation runtime (input hold) hold (execute p) operation -∗
    publication_spec runtime hold denotes owns publish -∗
    spec p valid runtime receiver optional (owned_binding denotes owns binding_for).
  Proof.
    iIntros "#Hone #Hopt #Hop #Hpub".
    iPoseProof (decode_ok with "Hone Hopt") as "#Hdecode".
    iPoseProof (FourLoans.implement runtime receiver receiver optional optional hold hold
      (accepted_ref hold) (accepted_ref hold) required required nullable nullable
      hold denotes owns (execute p) operation publish (λ w a,valid w (code a))
      with "Hdecode Hop Hpub") as "H". iExact "H".
  Qed.
End Contract.
