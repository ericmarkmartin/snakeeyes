From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ImportExecution ModuleMetadata.
From SnakeEyes.Iris Require Import Contract Effects EffectConsequence OperatorPhase
  ObjectCall Loan Publication ImportExecution ModuleMetadata.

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

  Definition receive := pair_resources
    (pair_resources (pair_resources receiver receiver) optional) optional.
  Definition decode := pair_binding
    (pair_binding (pair_binding required required) nullable) nullable.
  Definition binding_for := loan_binding decode (publish_binding operation publish).

  Lemma decode_ok :
    loan_spec runtime receiver hold required -∗
    loan_spec runtime optional (accepted_ref hold) nullable -∗
    loan_spec runtime receive (input hold) decode.
  Proof.
    iIntros "#Hone #Hopt". unfold receive,decode.
    iApply (loan_pair with "[] Hopt"). iApply (loan_pair with "[] Hopt").
    by iApply (loan_pair with "Hone Hone").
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
    iPoseProof (publish_loan runtime receive (input hold) hold decode denotes owns publish
      (execute p) operation with "Hdecode Hpub Hop") as "#H".
    iIntros "!>" (n h src cp key co orig cached w _) "Hn Hh Hp Hc Hw".
    iApply (run_unary runtime receive (execute p) (owned_binding denotes owns binding_for)
      (n,h,src,cp) (key,co,orig,cached) w with "H [Hn Hh Hp Hc] Hw"); first by iFrame.
    iIntros (r t Hrun) "[[[Hn Hh] Hp] Hc] Hw". iExists t. by iFrame.
  Qed.
End Contract.
