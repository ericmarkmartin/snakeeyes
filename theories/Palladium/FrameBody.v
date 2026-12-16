From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  Expression ExpressionOwnership ExpressionBoundary ExpressionFrame ExpressionEntry
  ExpressionFrameRoots ExpressionBody FrameControl FrameSteps FrameOpenTyping FrameSoundness.

Section Ready.
  Context `{EqDecision Name} {W Frame Native : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable key : Frame.
  Local Notation body := (bodies key).
  Local Notation policy := (private_roots extra).
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation action := (enter m target).
  Definition stack_frame_ready f xs w :=
    ∃ code, lower_frame body xs = Some code ∧ Forall (live (heap w)) (body_roots body) ∧
      frame_typed api (body_pool body) (body_inputs xs) γ heap policy
        (frame_result (action f xs) w) [] code w.

  Lemma reuse_frame_ready f xs w :
    frame_ready api body γ heap extra xs w (action f xs) -> stack_frame_ready f xs w.
  Proof.
    intros (code & Hlower & Hlive & Htyped). exists code.
    split; first done. split; first done. by apply reuse_expression.
  Qed.

End Ready.

Section Body.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable key : Frame.
  Local Notation body := (bodies key).
  Local Notation policy := (private_roots extra).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation action := (enter m target).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).
  Local Notation python := (frame_participant api bodies).
  Local Notation p := (mixed (resolve m) python native).

  Local Notation effective := (replace_calls api (call m)).
  Local Notation ready := (stack_frame_ready effective bodies m γ heap extra key).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation runtime := (physical δ core).
  Local Notation calls := (call_spec m runtime hold (stack_call p δ)).
  Local Notation implements := (body_spec m runtime hold target (stack_body p δ target)).

  (* Carry the code root outside the active frame. The return
     continuation is polymorphic in the entire caller stack and
     consumes exactly the result of this call. *)
  Theorem python_frame_from_runtime :
    (□ ∀ f xs w, ⌜resolve m f xs w = target⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
        hold f ∗ refs xs ∗ core w None ∗ ⌜ready f xs w⌝) -∗
    calls -∗ implements.
  Proof.
    iIntros "#Hready #Hcalls !>" (f xs w Hsel) "Hf Hxs [Ht Hcore]".
    iDestruct ("Hready" $! f xs w with "[//] Hf Hxs Hcore")
      as "(Hf & Hxs & Hcore & %Hready)".
    destruct Hready as (code & Hlower & Hlive & Htyped).
    iIntros (ks Φ) "Hk".
    cbn [begin_body mixed start_mixed launch frame_participant].
    rewrite (start_lowered _ _ _ Hlower).
    iApply (sequential_update (stack_sequence p) δ).
    iMod (frame_load body γ heap extra xs w Hlive with "Hxs Hcore") as "[Hcode Hframe]".
    iModIntro.
    iApply (frame_typed_wp api bodies native m γ δ heap extra (body_pool body)
      (body_inputs xs) ks Φ (action f xs) w [] code w Htyped
      with "Hcalls Ht Hframe").
    iIntros (out after Hrun) "Ht Hframe".
    iMod (frame_unload body γ heap extra xs after out with "Hcode Hframe")
      as "(Hxs & Hresult & Hcore)".
    iModIntro. iApply ("Hk" $! out). iExists after. by iFrame.
  Qed.

  Theorem python_frame_open :
    (∀ f xs w, resolve m f xs w = target -> ready f xs w) ->
    calls -∗ implements.
  Proof.
    intros Hready. iIntros "Hcalls". iApply (python_frame_from_runtime with "[] Hcalls").
    iIntros "!>" (f xs w Hsel) "Hf Hxs Hcore". iFrame. iPureIntro. by apply Hready.
  Qed.

  (* An existing program compiled against this very call relation can
     be used unchanged. The preceding rules also work when the original
     API has no call implementation at all. *)
  Hypothesis linked : call_object api = call m.

  Corollary python_frame_direct :
    (∀ f xs w, resolve m f xs w = target ->
      stack_frame_ready api bodies m γ heap extra key f xs w) -> calls -∗ implements.
  Proof.
    intros Hready. apply python_frame_open.
    have E : effective = api by rewrite -linked; destruct api.
    by rewrite E.
  Qed.

  Corollary python_frame_body :
    (∀ f xs w, resolve m f xs w = target ->
      frame_ready api body γ heap extra xs w (action f xs)) ->
    calls -∗ implements.
  Proof.
    intros Hready. apply python_frame_direct. intros f xs w Hsel.
    by apply reuse_frame_ready, Hready.
  Qed.
End Body.
