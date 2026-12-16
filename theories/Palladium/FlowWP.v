From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantSum MemberWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionEntry FrameControl FrameSteps FrameOpenTyping SortServices SortTyping
  Segment SegmentMember SegmentSoundness BlockControl BlockRoots Flow FlowControl FlowTyping.

Section Soundness.
  Context `{EqDecision Name} {W L Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : L -> Flow.routine Name Id.
  Variable host : participant W Id Id Frame A B.
  Local Notation python := (flow_participant api boolean bodies).
  Variable member : participant_embedding python host.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable table : pools Id.
  Variable ks : list (B + K)%type.
  Variable Φ : api_result Id Id -> iProp Σ.
  Variable action : effect W Id Id.
  Variable initial : W.
  Local Notation post := (frame_result action initial).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation p := (mixed (resolve m) host native).
  Local Notation embedded := (nested_member member (python_member (resolve m) host native)).
  Local Notation seg path := (hosted_segment member (flow_segment api boolean bodies path)).
  Local Notation wp := (stack_wp p δ).
  Local Notation execute c := (wp (Executing (member_code embedded c) ks) Φ).
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation locals := (input_roots table).
  Local Notation calls :=
    (call_spec m (physical δ (graph_runtime heap γ id extra)) (root γ) (stack_call p δ)).
  Local Notation tag := (tagged_exit (Id:=Id) ObjectValue).
  Local Notation done inputs path r := ((FrameCode table inputs (Complete r),path)).
  Local Notation step := (wp_member_step p embedded δ).

  Definition flow_return inputs :=
    (∀ out after, ⌜action initial out after⌝ -∗ token (after,pending out) -∗
      frame (result_roots (tag out) ++ locals inputs) after (pending out) ==∗
      wp (Returning out ks) Φ)%I.

  Lemma wp_flow_exit inputs path r w :
    (∃ c, path = ExitRoute c) ∨ (∃ e, r = Raised e) ->
    post r w ->
    token (w,pending r) -∗ frame (result_roots r ++ locals inputs) w (pending r) -∗
    flow_return inputs -∗ execute (done inputs path r).
  Proof.
    iIntros (Hstop (out & -> & Hout)) "Ht Hframe Hreturn".
    have Hp : pending (tag out) = pending out by destruct out.
    iEval (rewrite Hp) in "Ht Hframe".
    have Hend act t :
      move python (done inputs path (tag out)) (w,pending out) act t <->
      responds (tag out) (w,pending out) act t.
    { destruct out, path; try done; naive_solver. }
    iApply (step _ _ (w,pending out) with "Ht").
    { exists (Respond out), w. apply Hend. by exists out. }
    iIntros (cmd t Hmove) "Ht". apply Hend in Hmove as (u & Htag & [= -> _] & ->).
    have -> : u = out by destruct out, u; inversion Htag.
    by iApply ("Hreturn" $! out t with "[//] Ht Hframe").
  Qed.

  Lemma wp_flow_bind inputs c rest v w :
    token (w,None) -∗
    (token (w,None) -∗ execute (begin_routes table (v :: inputs) rest)) -∗
    execute (done inputs (BindRoute c rest) (Returned v)).
  Proof.
    iIntros "Ht Hnext". iApply (step _ _ (w,None) with "Ht").
    { exists (Continue (begin_routes table (v :: inputs) rest) None), w. done. }
    iIntros (act t [[= <-] ->]) "Ht". iModIntro. by iApply "Hnext".
  Qed.

  (* Consume just the test result. A selected operand saved in a
     local survives even if both roots designate the same Boolean. *)
  Lemma wp_flow_test inputs c yes no v b w :
    branch_bit boolean v = Some b ->
    token (w,None) -∗ frame (value_roots v ++ locals inputs) w None -∗
    (token (w,None) -∗ frame (locals inputs) w None -∗
      execute (begin_routes table inputs (select_arm b yes no))) -∗
    execute (done inputs (TestRoute c yes no) (Returned v)).
  Proof.
    iIntros (Hbit) "Ht Hframe Hnext". iApply (step _ _ (w,None) with "Ht").
    { exists (Continue (begin_routes table inputs (select_arm b yes no)) None), w. by exists b. }
    iIntros (cmd t (d & Hd & [= <-] & ->)) "Ht".
    rewrite Hbit in Hd. injection Hd as <-.
    iMod (release_temporaries γ heap policy [] (value_roots v) (locals inputs) w None
      with "Hframe") as "Hframe".
    iModIntro. by iApply ("Hnext" with "Ht Hframe").
  Qed.

  Theorem routes_wp path inputs w :
    routes_typed effective boolean table γ heap policy SharedCalls post path inputs w ->
    calls -∗ token (w,None) -∗ frame (locals inputs) w None -∗ flow_return inputs -∗
    execute (begin_routes table inputs path).
  Proof.
    induction path as [c|c rest IH|c yes IHy no IHn] in inputs,w |- *.
    - iIntros (Htyped) "Hcalls Ht Hframe Hreturn".
      iApply (segment_typed_wp api host (seg (ExitRoute c)) native m γ δ heap extra table
        inputs ks Φ post [] c w Htyped with "Hcalls Ht Hframe").
      iIntros (r t Hr) "Ht Hframe".
      iApply (wp_flow_exit _ (ExitRoute c) r t (or_introl (ex_intro _ c eq_refl)) Hr
        with "Ht Hframe Hreturn").
    - iIntros (Htyped) "#Hcalls Ht Hframe Hreturn".
      cbn [routes_typed typing_for] in Htyped.
      iApply (segment_typed_wp api host (seg (BindRoute c rest)) native m γ δ heap extra table
        inputs ks Φ _ [] c w Htyped with "Hcalls Ht Hframe").
      iIntros ([v|e] t Hr) "Ht Hframe".
      + iApply (wp_flow_bind with "Ht"). iIntros "Ht".
        iApply (IH (v :: inputs) t Hr with "Hcalls Ht [Hframe]").
        { iEval (cbn [result_roots]) in "Hframe".
          by iEval (rewrite (store_local γ heap policy table v inputs t None)) in "Hframe". }
        iIntros (out after Hout) "Ht Hframe".
        iMod (release_local with "Hframe") as "Hframe".
        by iApply ("Hreturn" $! out after with "[//] Ht Hframe").
      + iApply (wp_flow_exit _ _ (Raised e) t (or_intror (ex_intro _ e eq_refl)) Hr
          with "Ht Hframe Hreturn").
    - iIntros (Htyped) "#Hcalls Ht Hframe Hreturn".
      cbn [routes_typed typing_for] in Htyped.
      iApply (segment_typed_wp api host (seg (TestRoute c yes no)) native m γ δ heap extra table
        inputs ks Φ _ [] c w Htyped with "Hcalls Ht Hframe").
      iIntros ([v|e] t Hr) "Ht Hframe".
      + unfold classified in Hr. destruct (branch_bit boolean v) as [b|] eqn:Hbit; last done.
        iApply (wp_flow_test _ _ _ _ v b t Hbit with "Ht Hframe").
        iIntros "Ht Hframe". destruct b.
        * by iApply (IHy inputs t Hr with "Hcalls Ht Hframe Hreturn").
        * by iApply (IHn inputs t Hr with "Hcalls Ht Hframe Hreturn").
      + iApply (wp_flow_exit _ _ (Raised e) t (or_intror (ex_intro _ e eq_refl)) Hr
          with "Ht Hframe Hreturn").
  Qed.
End Soundness.
