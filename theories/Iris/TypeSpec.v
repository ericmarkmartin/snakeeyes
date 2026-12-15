From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo TypeSpec.
From SnakeEyes.Iris Require Import Contract.

Section Types.
  Context {Σ : gFunctors} {W O P E H S : Type}.
  Variable model : creation_model W O P E.
  Variable last alignment : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : H -> option O -> iProp Σ.
  Variable description : S -> declaration P -> iProp Σ.

  Definition inputs (h : arguments H S) (req : request O P) : iProp Σ :=
    (argument (meta_arg h) (meta_arg req) ∗ argument (module_arg h) (module_arg req) ∗
     description (declaration_arg h) (declaration_arg req) ∗
     argument (bases_arg h) (bases_arg req))%I.

  Definition construction_spec how (entry : binding Σ (arguments H S) (api_result O E)) : iProp Σ :=
    (□ ∀ h req w, ⌜permitted how req ∧ admissible model w req⌝ -∗
       inputs h req -∗ runtime w None -∗
       run entry h (unary_post runtime inputs (create model last alignment how) h req w))%I.

  Lemma constructed_origin how entry h req w :
    permitted how req -> admissible model w req ->
    construction_spec how entry -∗ inputs h req -∗ runtime w None -∗
    run entry h (λ out, inputs h req ∗ ∃ after, ⌜create model last alignment how req w out after⌝ ∗
      ⌜match out with
        | Returned cls => origin (types model) after cls = module_arg req
        | Raised _ => True
        end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hhow Hreq) "#Hapi Hin Hw".
    iPoseProof ("Hapi" with "[] Hin Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[$ Hw]". iExists after. iFrame. iSplit; first done.
    iPureIntro. destruct out as [cls|e]; last done. by eapply created_module.
  Qed.

  Variable raw : H -> O -> iProp Σ.

  Definition ready_spec (entry : binding Σ H (api_result unit E)) : iProp Σ :=
    (□ ∀ p cls w, ⌜ready_input model w cls⌝ -∗ raw p cls -∗ runtime w None -∗
       run entry p (unary_post runtime raw (make_ready model) p cls w))%I.

  Lemma already_ready entry p cls w :
    ready_input model w cls -> ready (types model) w cls ->
    ready_spec entry -∗ raw p cls -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned tt⌝ ∗ raw p cls ∗ runtime w None)%I.
  Proof.
    iIntros (Hinput Hready) "#Hapi Hp Hw".
    iPoseProof ("Hapi" with "[] Hp Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after [Hstep _]) "[$ Hw]".
    destruct (Hstep Hready) as [-> ->]. by iFrame.
  Qed.
End Types.
