From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length LengthConversion LengthHint
  EffectProgram HintProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods LengthConversion ExceptionFilter
  Ownership GraphTransition PoolCall ProgramCall Realization HintResult LengthHint RealizeHint.

Section Implementation.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation runtime := (state (W:=W) γ pool η).
  Local Notation hold := (root γ).
  Context {maximum : Z}.
  Variable p : hint_program W Id Id maximum.
  Variable default : length_value maximum.
  Local Notation len := (length_value maximum).
  Local Notation m := (model p).
  Local Notation issue fn := (PoolCall.invoke γ pool η fn (λ _ : len, None)).
  Local Notation primary := (PoolCall.invoke γ pool η (measure p) (λ _, None)).
  Local Notation discover := (PoolCall.invoke γ pool η (lookup p) id).
  Local Notation enter := (PoolCall.invoke γ pool η (HintProgram.invoke p) Some).
  Local Notation release := (ProgramCall.release γ pool η (drop p)).
  Local Notation checking :=
    (ProgramCall.read γ pool η (λ e (_ : W), is_type_error p e)).
  Local Notation clear := (PoolCall.dismiss γ pool η (HintProgram.clear p)).
  Local Notation inspect :=
    (ProgramCall.read γ pool η (λ x w, HintProgram.inspect p w x)).
  Local Notation invalid := (issue (λ x, fail (wrong p x))).
  Local Notation fault := (issue (λ why, fail (HintProgram.invalid p why))).
  Local Notation validate := (convert_binding default inspect release fault invalid).

  Definition estimator := entry default primary discover enter release checking clear validate.

  Lemma realize_conversion : realizable validate.
  Proof.
    apply realize_validate; [apply ProgramCall.realize_release|apply realize_invoke|apply ProgramCall.realize_read|].
    apply realize_invoke.
  Qed.

  Lemma realize_estimator : realizable estimator.
  Proof.
    apply realize_estimate; [apply ProgramCall.realize_release|apply realize_invoke|apply realize_invoke|
      apply realize_invoke|apply ProgramCall.realize_read|apply realize_dismiss|apply realize_conversion].
  Qed.

  Hypothesis Hlive : ∀ x, live pool x.

  Lemma measure_ok : ⊢ measure_spec m runtime hold primary.
  Proof.
    iIntros "!>" (x w) "Hx Hw".
    iPoseProof (run_program γ pool η Hlive (measure p) (λ _, None) x w with "Hw") as "H".
    iApply (run_effect_wand with "H"). by iIntros (out last _) "_".
  Qed.

  Lemma lookup_ok : ⊢ lookup_spec m runtime hold discover.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_effect_frame with "Hx").
    by iApply (run_program γ pool η Hlive (lookup p) id with "Hw").
  Qed.

  Lemma invoke_ok : ⊢ invoke_spec m runtime hold enter.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_effect_frame with "Hx").
    by iApply (run_program γ pool η Hlive (HintProgram.invoke p) Some with "Hw").
  Qed.

  Lemma type_test_ok : ⊢ exception_test_spec runtime (type_error m) checking.
  Proof.
    iIntros "!>" (e w) "Hw".
    iApply (ProgramCall.run_read γ pool η Hlive _ e w (Some e) _ with "Hw"). by iIntros "$".
  Qed.

  Lemma dismiss_ok :
    ⊢ exception_clear_spec runtime (type_error m) (LengthHint.dismiss m) clear.
  Proof.
    iIntros "!>" (e w _) "Hw". iApply (run_dismiss with "Hw").
    iIntros "Hw". iExists (HintProgram.clear p e w). by iFrame.
  Qed.

  Lemma inspect_ok : ⊢ read_spec m runtime hold inspect.
  Proof.
    iIntros "!>" (x w) "Hx Hw".
    iApply (ProgramCall.run_read γ pool η Hlive _ x w None _ with "Hw"). iIntros "Hw". by iFrame.
  Qed.

  Lemma invalid_ok : ⊢ invalid_spec m runtime hold invalid.
  Proof.
    iIntros "!>" (x w) "Hx Hw".
    iPoseProof (run_report γ pool η Hlive (B:=len) (wrong p) x w with "Hw") as "H".
    iApply (run_effect_wand with "H"). by iIntros (out last _) "_".
  Qed.

  Lemma fault_ok :
    ⊢ length_fault_spec runtime maximum (invalid_length m) fault.
  Proof.
    iIntros "!>" (why w) "Hw".
    by iApply (run_report γ pool η Hlive (HintProgram.invalid p) why w with "Hw").
  Qed.

  Lemma validate_ok :
    ⊢ length_conversion_spec runtime hold maximum (LengthHint.convert m default) validate.
  Proof.
    iApply (convert_ok m default runtime hold with "[] [] [] []").
    - iApply inspect_ok.
    - iApply (release_ok γ pool η Hlive).
    - iApply fault_ok.
    - iApply invalid_ok.
  Qed.

  Lemma estimator_ok : ⊢ hint_spec m default runtime hold estimator.
  Proof.
    iApply (implementation m default runtime hold with "[] [] [] [] [] [] []").
    - iApply measure_ok.
    - iApply lookup_ok.
    - iApply invoke_ok.
    - iApply (release_ok γ pool η Hlive).
    - iApply type_test_ok.
    - iApply dismiss_ok.
    - iApply validate_ok.
  Qed.

  Lemma execute x w :
    let answer := HintProgram.run p default x w in
    hold x -∗ runtime w None ==∗ hold x ∗ runtime answer.2 (pending answer.1).
  Proof.
    iIntros (answer) "Hx Hw". iPoseProof estimator_ok as "#Hestimate".
    iPoseProof ("Hestimate" $! x w with "Hx Hw") as "H".
    iMod (realize_estimator x _ with "H") as (r) "H".
    iDestruct "H" as (last Hstep) "[Hx Hw]".
    apply (run_ok p default x w) in Hstep as [-> ->]. by iFrame.
  Qed.
End Implementation.
