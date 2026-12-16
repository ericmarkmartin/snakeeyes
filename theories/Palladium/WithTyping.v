From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack ContextManager
  Interop CallStack CallExecution Participants.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Interop ExceptionStack
  ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP StackWP Phases PhaseWP
  Expression ExpressionMachine ExpressionFrame ExpressionFrameRoots ExpressionOwnership
  ExpressionBoundary FrameControl FrameSteps SortServices HandlerAssets ManagerAssets
  ManagerControl ManagerStack Segment InlineExpression WithSource WithCheck WithProgram InlineWP WithTransfer WithWP.

Definition lexical_roots {Name Id} (source : with_return Name Id) xs :=
  body_roots (suite source) ++ xs.

Section Typing.
  Context {Name W Slot : Type} `{EqDecision Name, Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable model : context_model W Id Slot Id.
  Variable source : with_return Name Id.
  Variable xs : list Id.
  Variable code : with_code.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation body := (suite source).
  Local Notation table := (body_pool body).
  Local Notation hold := (root γ).
  Local Notation refs := (list_roots γ).
  Local Notation locals := (refs (lexical_roots source xs)).
  Local Notation roots := (private_roots (λ w _, extra w)).
  Local Notation needs args := (services api table (body_inputs args) γ heap roots SharedCalls []).

  (* Services for the suite are required only for worlds and
     bindings actually produced by the header and __enter__. *)
  Definition with_services w :=
    needs xs (acquire_code code) w ∧
    ∀ x mid saved v u, acquire_expression api source xs w (Returned x) mid ->
      enter_context model x mid (Returned (saved,v)) u ->
      needs (v :: xs) (suite_code code) u.

  Lemma lexical_header :
    locals ⊣⊢ hold (code_identity body) ∗ refs (input_roots table (body_inputs xs)).
  Proof.
    by rewrite body_argument_roots /lexical_roots /body_roots /= list_roots_cons.
  Qed.

  Lemma lexical_suite v :
    hold v ∗ locals ⊣⊢
      hold (code_identity body) ∗ refs (input_roots table (body_inputs (v::xs))).
  Proof.
    rewrite lexical_header !body_argument_roots !list_roots_app list_roots_cons.
    iSplit; iIntros "H"; iDestruct "H" as "(H1 & H2 & H3 & H4)"; iFrame.
  Qed.
End Typing.

Section Execution.
  Context `{EqDecision Name} {W Slot Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id ->
    procedures W Id Id Frame Native (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : participant W Id Id (option Native) C K.
  Variable source : with_return Name Id.
  Variable xs : list Id.
  Variable code : with_code.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation body := (suite source).
  Local Notation table := (body_pool body).
  Local Notation actual := (replace_calls api (call (stack_semantics (p s)))).
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (with_jobs p (embed_code seg) s config table xs code).
  Local Notation hold := (root γ).
  Local Notation locals := (list_roots γ (lexical_roots source xs)).
  Local Notation managed := (managed_runtime γ η δ heap extra s).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation linked := (call_spec (stack_semantics (p s))
    (physical δ core) hold (stack_call (p s) δ)).
  Local Notation needed := (with_services actual model source xs code γ heap extra).
  Local Notation acquire := (acquire_expression actual source xs).

  Hypothesis Hr : returns_from seg.
  Hypothesis Hp : p s = mixed choose python native.
  Hypothesis Hcheck : object_with source (length xs) = Some code.

  Lemma typed_header w :
    needed w ->
    linked -∗ locals -∗ managed w None -∗
    job_wp δ (with_header p (embed_code seg) s table xs code) (acquire_post managed hold locals acquire w).
  Proof.
    intros [Hready _].
    destruct (proj1 (object_with_iff source xs code) Hcheck) as [Hemit [Hsort _]].
    apply emit_with_valid in Hemit as (_ & _ & Hinputs & Hlower & _).
    iIntros "#Hlink Hl [Hw Hs]". iEval (rewrite lexical_header) in "Hl".
    iDestruct "Hl" as "[Hcode Hin]".
    iEval (rewrite Hp) in "Hlink". rewrite /with_header Hp.
    rewrite Hp in Hready.
    iPoseProof (wp_checked_inline api python seg native _ γ δ heap (λ u _,extra u)
      table _ _ Hr _ _ _ Hinputs Hlower Hsort Hready with "Hlink Hin Hw") as "Hrun".
    iApply (sequential_wand with "Hrun"). iIntros (r) "H".
    iDestruct "H" as (u Hrun) "(Hin & Hr & Hw)". iExists u.
    iSplit; first done. rewrite lexical_header. by iFrame.
  Qed.

  Lemma typed_suite w :
    needed w -> linked -∗
    ∀ x mid, ⌜acquire w (Returned x) mid⌝ -∗
      suite_spec model managed hold locals (suite_expression actual source xs) jobs δ x mid.
  Proof.
    intros [_ Hready].
    destruct (proj1 (object_with_iff source xs code) Hcheck) as [Hemit [_ Hsort]].
    apply emit_with_valid in Hemit as (_ & _ & Hinputs & _ & Hlower).
    iIntros "#Hlink" (x mid Hacq). iIntros "!>" (saved v u Henter) "Hv Hl [Hw Hs]".
    specialize (Hready _ _ _ _ _ Hacq Henter).
    have Hv : (with_locals source xs v).*2 = body_inputs (v::xs).
    { by change (ObjectValue v :: (body_locals body xs).*2 = body_inputs (v::xs)); rewrite Hinputs. }
    iCombine "Hv Hl" as "Hin". iEval (rewrite (lexical_suite source xs γ v)) in "Hin".
    iDestruct "Hin" as "[Hcode Hin]".
    iEval (rewrite Hp) in "Hlink". rewrite /with_jobs /with_body Hp.
    rewrite Hp in Hready.
    iPoseProof (wp_checked_inline api python seg native _ γ δ heap (λ z _,extra z)
      table _ _ Hr (with_locals source xs v) (body_statement body) u
      Hv Hlower Hsort Hready with "Hlink Hin Hw") as "Hrun".
    iApply (sequential_wand with "Hrun"). iIntros (r) "H".
    iDestruct "H" as (z Hrun) "(Hin & Hr & Hw)". iExists z.
    iCombine "Hcode Hin" as "Hin". iEval (rewrite -(lexical_suite source xs γ v)) in "Hin".
    iDestruct "Hin" as "[Hv Hl]". iSplit; first done. by iFrame.
  Qed.
End Execution.
