From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionEntry FrameControl FrameSteps FrameOpenTyping SortServices SortTyping
  Segment SegmentSoundness Block BlockControl BlockTyping BlockRoots.

Section Soundness.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable table : pools Id.
  Variable ks : list (block_save Id + K)%type.
  Variable Φ : api_result Id Id -> iProp Σ.
  Variable action : effect W Id Id.
  Variable initial : W.
  Local Notation post := (frame_result action initial).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation python := (block_participant api bodies).
  Local Notation p := (mixed (resolve m) python native).
  Local Notation wp := (stack_wp p δ).
  Local Notation execute c := (wp (Executing (inl c) ks) Φ).
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation locals := (input_roots table).
  Local Notation calls :=
    (call_spec m (physical δ (graph_runtime heap γ id extra)) (root γ) (stack_call p δ)).
  Local Notation tag := (tagged_exit (Id:=Id) ObjectValue).
  Local Notation done inputs tail out := ((FrameCode table inputs (Complete out),tail)).

  Definition block_return inputs :=
    (∀ out after, ⌜action initial out after⌝ -∗ token (after,pending out) -∗
      frame (result_roots (tag out) ++ locals inputs) after (pending out) ==∗
      wp (Returning out ks) Φ)%I.

  Lemma wp_block_exit inputs tail r w :
    tail = None ∨ (∃ e, r = Raised e) ->
    post r w ->
    token (w,pending r) -∗ frame (result_roots r ++ locals inputs) w (pending r) -∗
    block_return inputs -∗ execute (done inputs tail r).
  Proof.
    iIntros (Hstop (out & -> & Hout)) "Ht Hframe Hreturn".
    have Hp : pending (tag out) = pending out by destruct out.
    iEval (rewrite Hp) in "Ht Hframe".
    have Hend act t :
      move python (done inputs tail (tag out)) (w,pending out) act t <->
      responds (tag out) (w,pending out) act t.
    { destruct out, tail; try done. naive_solver. }
    iApply (wp_python_step _ _ _ _ _ _ (w,pending out) with "Ht").
    { exists (Respond out), w. apply Hend. by exists out. }
    iIntros (cmd t Hmove) "Ht". apply Hend in Hmove as (u & Htag & [= -> _] & ->).
    have -> : u = out by destruct out, u; inversion Htag.
    by iApply ("Hreturn" $! out t with "[//] Ht Hframe").
  Qed.

  Lemma wp_block_save inputs rest v w :
    token (w,None) -∗
    (token (w,None) -∗ execute (begin_segments table (v :: inputs) rest)) -∗
    execute (done inputs (Some rest) (Returned v)).
  Proof.
    iIntros "Ht Hnext". iApply (wp_python_step _ _ _ _ _ _ (w,None) with "Ht").
    { exists (Continue (begin_segments table (v :: inputs) rest) None), w. done. }
    iIntros (act t [[= <-] ->]) "Ht". iModIntro. by iApply "Hnext".
  Qed.

  (* Each successful initializer transfers its result into the
     extended input ledger. Exit continuations unwind the locals
     on either an ordinary return or a propagated exception. *)
  Theorem segments_wp program inputs w :
    segments_typed effective table γ heap policy SharedCalls post program inputs w ->
    calls -∗ token (w,None) -∗ frame (locals inputs) w None -∗ block_return inputs -∗
    execute (begin_segments table inputs program).
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *.
    - iIntros (Htyped) "Hcalls Ht Hframe Hreturn".
      iApply (segment_typed_wp api python (block_segment api bodies None) native
        m γ δ heap extra table inputs ks Φ post [] code w Htyped with "Hcalls Ht Hframe").
      iIntros (r t Hr) "Ht Hframe".
      iApply (wp_block_exit _ None r t (or_introl eq_refl) Hr with "Ht Hframe Hreturn").
    - iIntros (Htyped) "#Hcalls Ht Hframe Hreturn".
      cbn [segments_typed typing_for] in Htyped.
      iApply (segment_typed_wp api python (block_segment api bodies (Some rest)) native
        m γ δ heap extra table inputs ks Φ _ [] code w Htyped with "Hcalls Ht Hframe").
      iIntros ([v|e] t Hr) "Ht Hframe".
      + iApply (wp_block_save with "Ht"). iIntros "Ht".
        iApply (IH (v :: inputs) t Hr with "Hcalls Ht [Hframe]").
        { iEval (cbn [result_roots]) in "Hframe".
          by iEval (rewrite (store_local γ heap policy table v inputs t None)) in "Hframe". }
        iIntros (out after Hout) "Ht Hframe".
        iMod (release_local with "Hframe") as "Hframe".
        by iApply ("Hreturn" $! out after with "[//] Ht Hframe").
      + iApply (wp_block_exit _ _ (Raised e) t (or_intror (ex_intro _ e eq_refl)) Hr
          with "Ht Hframe Hreturn").
  Qed.
End Soundness.
