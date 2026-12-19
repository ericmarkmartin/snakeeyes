From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects FrameScopes Evaluation
  EvalStages EvalProgram ExtendedStages ExtendedRefinement ExtendedProgram ExtendedSurface.
From SnakeEyes.Iris Require Import Contract Ownership Reference Loan GuardedUnary
  Publication OptionalPublication OptionalExport Evaluation PrivateReply EvalInputs
  EvalExport EvalProgram ExtendedInputs ExtendedBinding ExtendedProgram Realization
  RealizePublication.

Section Surface.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable sc : scopes S A Id Id.
  Variable shape_of : S -> Id -> option shape.
  Variable dictionary mapping : S -> Id -> Prop.
  Variable cells : S -> Id -> nat -> Prop.
  Local Notation model := (Runtime.ExtendedSurface.model c sc shape_of dictionary mapping cells).
  Local Notation p := (Runtime.ExtendedProgram.public c).
  Local Notation q := (Runtime.ExtendedStages.project model).
  Local Notation ordinary := (Runtime.ExtendedProgram.ordinary c).

  Section Projection.
    Context {Σ : gFunctors} {Arg V : Type}.
    Variable runtime : S -> option Id -> iProp Σ.
    Variable input : Arg -> environment Id -> parameters Id -> iProp Σ.
    Variable reference : option Id -> V -> iProp Σ.

    Theorem projection maximum (api : binding Σ Arg V) :
      extended_spec model runtime input maximum reference api ⊣⊢
        spec runtime input reference p (condition model maximum) api.
    Proof.
      rewrite ExtendedBinding.projection.
      iSplit; iApply ExtendedBinding.refine; try done.
      - intros s x _. apply (ExtendedRefinement.refine q p
          (Runtime.ExtendedSurface.backward c sc shape_of dictionary mapping cells)).
      - intros s x _. apply (ExtendedRefinement.refine p q
          (Runtime.ExtendedSurface.forward c sc shape_of dictionary mapping cells)).
    Qed.

    Lemma ordinary_projection (args : Arg -> environment Id -> iProp Σ) api :
      eval_spec model runtime args api ⊣⊢
      guarded_unary runtime args (λ s env,valid model s env Evaluation.empty)
        (EvalStages.evaluate (Runtime.EvalProgram.public ordinary)) api.
    Proof.
      exact (GuardedUnary.equiv runtime args (λ s env,valid model s env Evaluation.empty)
        (eval_code model) (EvalStages.evaluate (Runtime.EvalProgram.public ordinary)) api
        (λ s env _ out t,ordinary_exact c sc shape_of dictionary mapping cells env s out t)).
    Qed.
  End Projection.

  Variable pool : object_heap Id.

  Lemma ordinary_supported :
    supported c pool -> EvalProgram.supported ordinary pool.
  Proof.
    intros Hsafe. constructor.
    - exact (builtins_ok c pool Hsafe).
    - exact (InvocationProgram.function_ok _ _ (functions_ok c pool Hsafe)).
    - intros a s. exact (InvocationProgram.activation_ok _ _ (functions_ok c pool Hsafe)
        (a.1,a.2,arguments Evaluation.empty,None) s).
    - exact (InvocationProgram.result_ok _ _ (functions_ok c pool Hsafe)).
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (private_roots γ pool η).
  Local Notation runner := (ExtendedProgram.entry c pool γ η).
  Local Notation borrow := (ExtendedInputs.resources hold).

  (* A binding may pack argument loans from arbitrary handle types.
     The output adapter supplies a distinct reference only for a hit. *)
  Theorem publish {Arg V K} (input : Arg -> environment Id -> parameters Id -> iProp Σ)
      (denotes : V -> option K -> Prop) owns maximum resolve give :
    supported c pool ->
    loan_spec current (receive input) borrow resolve -∗
    optional_publication_spec current hold denotes owns give -∗
    extended_spec model current input maximum (optional_owned denotes owns)
      (optional_export resolve runner give).
  Proof.
    iIntros (Hsafe) "Hloan Hpub". rewrite projection.
    iApply (ExtendedBinding.publish p current input borrow hold denotes owns
      (condition model maximum) resolve runner give with "Hloan [] Hpub").
    iApply (ExtendedProgram.hidden c pool γ η borrow Hsafe).
  Qed.

  Definition logical_input a env params := logical_handle borrow a (env,params).
  Definition logical := optional_export identity_binding runner
    (optional_publisher None publish_logical).

  Theorem logical_ok maximum :
    supported c pool ->
    ⊢ extended_spec model current logical_input maximum
      (optional_owned (@eq (option Id)) (logical_handle hold)) logical.
  Proof.
    intros Hsafe. iApply (publish logical_input (@eq (option Id)) (logical_handle hold)
      maximum identity_binding (optional_publisher None publish_logical) Hsafe).
    - iIntros "!>" (a [env params] s) "[-> Ha] Hw".
      iFrame. iSplit; first done. iIntros "Ha". by iFrame.
    - iApply publish_optional; first done. iApply logical_publication.
  Qed.

  Lemma realize_logical : realizable logical.
  Proof.
    apply realize_export; [apply realize_identity|apply ExtendedProgram.realize|].
    apply realize_optional,RealizePublication.realize_logical.
  Qed.

  Definition simple := EvalExport.logical hold (EvalProgram.entry ordinary pool γ η).

  Theorem simple_ok :
    supported c pool ->
    ⊢ eval_spec model current (EvalExport.logical_input hold) simple.
  Proof.
    intros Hsafe. rewrite ordinary_projection. iApply guard.
    iApply EvalExport.logical_ok.
    iApply (EvalProgram.hidden ordinary pool γ η (EvalInputs.resources hold)
      (ordinary_supported Hsafe)).
  Qed.
End Surface.
