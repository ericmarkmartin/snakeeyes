From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP
  ParticipantSum MemberWP ParameterPlan KeywordPack KeywordNative KeywordMember KeywordGraph.

Section Stack.
  Context {W Frame Native C K : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable p : procedures W Id Id Frame Native C K.
  Variable member : participant_embedding (keyword_participant tm signature err) (program_part p).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation hold := (root γ).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation shared := (physical δ runtime).
  Local Notation linked := (call_spec m shared hold (stack_call p δ)).
  Local Notation body k := (body_spec m shared hold k (stack_body p δ k)).
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation step := (wp_member_step p member δ).
  Local Notation request := (keyword_request tm signature).
  Local Notation move_key := (keyword_step tm signature err).

  Lemma resume_keyword_member ks out w Φ :
    token (w,pending out) -∗
    (token (w,pending out) ==∗ wp (Returning out ks) Φ) -∗
    wp (Returning out (member_slot member tt :: ks)) Φ.
  Proof.
    iIntros "Ht H". iApply (wp_member_resume p member δ _ _ w with "Ht"). iIntros "Ht".
    iApply (step (ForwardKeywords out) ks (w,pending out) with "Ht").
    { do 2 eexists. apply EndKeywords. }
    iIntros (act after Hmove) "Ht".
    change (move_key (ForwardKeywords out) (w,pending out) act after) in Hmove.
    inversion Hmove; subst. by iApply "H".
  Qed.

  Hypothesis Hdefaults : defaults_live heap signature.
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  (* One dispatch step opens the adapter. It either reports a
     reserved error, or lends the assigned values to a nested call
     at the same stack and closes the loans after resumption. *)
  Theorem keyword_member_body shape :
    linked -∗ body (member_label member shape).
  Proof.
    have launch_key f raw :
      begin_body p (member_label member shape) f raw = member_code member (PrepareKeywords shape raw)
      by exact (member_start member shape f raw).
    iIntros "#Hlink !>" (adapter raw w Hselect) "Ha Hraw [Ht Hw]".
    iIntros (ks Φ) "Hreturn".
    rewrite launch_key.
    iApply (step (PrepareKeywords shape raw) ks (w,None) with "Ht").
    { do 2 eexists. apply StartKeywords. }
    iIntros (act u Hmove) "Ht".
    change (move_key (PrepareKeywords shape raw) (w,None) act u) in Hmove.
    inversion Hmove; subst. unfold keyword_command.
    destruct (request u shape raw) as [[f xs]|] eqn:Hreq.
    - iMod (loan_keyword_request γ heap extra tm signature _ _ _ _ _ Hdefaults Hreq
        with "Hraw Hw") as "(Hf & Hxs & Hw & Hclose)".
      iModIntro. iPoseProof ("Hlink" $! f xs u with "Hf Hxs [$Ht $Hw]") as "Hrun".
      iApply ("Hrun" $! (member_slot member tt :: ks) Φ).
      iIntros (out) "H". iDestruct "H" as (last Hrun) "((Hf & Hxs & Hout) & Ht & Hu)".
      iApply (resume_keyword_member ks out last with "Ht"). iIntros "Ht".
      iMod ("Hclose" with "Hf Hxs Hu") as "[Hraw Hu]".
      iModIntro. iApply "Hreturn". iExists last. iFrame. iPureIntro.
      apply (proj2 (member_keywords tm signature err p member shape adapter raw u out last)).
      by rewrite Hreq.
    - iDestruct "Hw" as "[Hg He]". iDestruct "Hg" as (rs) "[Hs _]".
      iMod (root_acquire _ _ _ err (Herr u) with "Hs") as "[Hs Herr]".
      iMod (Hraise with "He") as "He".
      iModIntro. iApply "Hreturn". iExists u. iSplit.
      + iPureIntro. apply (proj2 (member_keywords tm signature err p member shape
          adapter raw u (Raised err) u)). by rewrite Hreq.
      + iFrame "Ha Hraw Ht He". iExists _. by iFrame.
  Qed.
End Stack.
