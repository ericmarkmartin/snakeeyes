From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList Size Methods Interop.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP StackWP ParticipantWP Phases PhaseWP
  Expression ExpressionMachine ExpressionEffects ExpressionLower ExpressionRuns ExpressionFrame
  ExpressionEntry ExpressionOwnership ExpressionBoundary FrameControl FrameSteps FrameOpenTyping
  FrameResults Segment SegmentSoundness OperandSort SortServices SortTyping WithSource InlineExpression.

Section Loan.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation refs := (list_roots γ).
  Local Notation frame := (protected_frame γ heap (private_roots extra)).

  (* The code pool and locals stay in the enclosing scope. A result
     that aliases an input still contributes an additional root. *)
  Lemma inline_return held (out : api_result Id Id) after :
    frame (result_roots (tagged_exit ObjectValue out) ++ held) after (pending out) -∗
    refs held ∗ success_refs (root γ) out ∗ core after (pending out).
  Proof.
    iIntros "[H Hrefs]". iDestruct "H" as (rs) "[Hstore Hextra]".
    iEval (rewrite list_roots_app) in "Hrefs".
    iDestruct "Hrefs" as "[Hr $]". iFrame "Hextra".
    destruct out as [x|e]; iEval (rewrite /= /list_roots big_sepL_singleton) in "Hr".
    - iSplitL "Hr"; first done. iExists _. by iFrame.
    - iSplitR; first done. iExists _. by iFrame.
  Qed.
End Loan.

Section Inline.
  Context {W Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable code : list instruction.
  Hypothesis Hreturn : returns_from seg.
  Local Notation p := (mixed (resolve m) python native).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation policy := (private_roots extra).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation rt := (physical δ core).
  Local Notation hold := (root γ).
  Local Notation calls := (call_spec m rt hold (stack_call p δ)).
  Local Notation held := (input_roots table inputs).
  Local Notation locals := (list_roots γ held).
  Local Notation job := (inline_job p (embed_code seg) table inputs code).

  Theorem wp_inline action w :
    frame_typed effective table inputs γ heap policy (frame_result action w) [] code w ->
    calls -∗ locals -∗ rt w None -∗
    job_wp δ job (λ out, ∃ u, ⌜action w out u⌝ ∗ locals ∗
                      success_refs hold out ∗ rt u (pending out)).
  Proof.
    intros Htyped. iIntros "#Hcall Hin [Ht Hcore]".
    iApply (segment_typed_wp api python seg native m γ δ heap extra table inputs []
      _ (frame_result action w) [] code w Htyped with "Hcall Ht [Hcore Hin]").
    { rewrite /active_roots /= expose_ledger. by iFrame. }
    iIntros (r u Hr) "Ht Hframe". destruct Hr as (out & -> & Hrun).
    have Herr : pending (tagged_exit ObjectValue out) = pending out by destruct out.
    iEval (rewrite Herr) in "Ht Hframe".
    iApply (wp_python_step _ _ _ _ _ _ (u,pending out) with "Ht").
    { exists (Respond out),u. apply Hreturn. by exists out. }
    iIntros (cmd t Hstep) "Ht". apply Hreturn in Hstep as (a & Htag & [= -> _] & ->).
    have -> : a = out by destruct out,a; inversion Htag.
    iDestruct (inline_return with "Hframe") as "(Hin & Hout & Hcore)".
    iModIntro. iApply (wp_finish with "Ht").
    iIntros "Ht". iExists t. by iFrame.
  Qed.

  Theorem wp_checked_inline `{EqDecision Label} (names : list (Label * datum Id)) stmt w :
    names.*2 = inputs ->
    lower_return (frame_layout table names) stmt = Some code ->
    check_result (runtime_layout table inputs) code = Some RefSort ->
    services effective table inputs γ heap policy SharedCalls [] code w ->
    calls -∗ locals -∗ rt w None -∗
    job_wp δ job (λ out, ∃ u, ⌜object_expression effective table names stmt w out u⌝ ∗
      locals ∗ success_refs hold out ∗ rt u (pending out)).
  Proof.
    intros Hinputs Hlower Hsort Hservices. apply wp_inline.
    eapply frame_reachable.
    - exact (check_typed _ _ _ _ _ _ SharedCalls _ _ _ Hsort Hservices).
    - intros [v|e] after n Hkind Hrun.
      + destruct v as [x|z]; last done. exists (Returned x). split; first done.
        rewrite /object_expression (lower_return_possible _ _ _ _ _ Hlower) Hinputs. by exists n.
      + exists (Raised e). split; first done.
        rewrite /object_expression (lower_return_possible _ _ _ _ _ Hlower) Hinputs. by exists n.
  Qed.
End Inline.
