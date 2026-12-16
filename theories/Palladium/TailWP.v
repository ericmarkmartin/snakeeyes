From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP
  ParticipantSum MemberWP TailService.

Section Adapter.
  Context {W Label Id E Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable plan : W -> Label -> list Id -> tail_decision Id E.
  Variable p : procedures W Id E Frame Native C K.
  Variable member : participant_embedding (tail_service plan) (program_part p).
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation shared := (physical δ runtime).
  Local Notation refs := (positional_refs hold).
  Local Notation body k := (body_spec m shared hold k (stack_body p δ k)).
  Local Notation linked := (call_spec m shared hold (stack_call p δ)).
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation step := (wp_member_step p member δ).

  Lemma wp_tail_resume ks out w Φ :
    token (w,pending out) -∗
    (token (w,pending out) ==∗ wp (Returning out ks) Φ) -∗
    wp (Returning out (member_slot member tt :: ks)) Φ.
  Proof.
    iIntros "Ht H". iApply (wp_member_resume p member δ _ _ w with "Ht"). iIntros "Ht".
    iApply (step (PassResult out) ks (w,pending out) with "Ht").
    { do 2 eexists. apply ReturnTail. }
    iIntros (act after Hmove) "Ht".
    change (tail_step plan (PassResult out) (w,pending out) act after) in Hmove.
    inversion Hmove; subst. by iApply "H".
  Qed.

  Variable key : Label.
  Hypothesis direct : ∀ raw w r, plan w key raw = AnswerNow r ->
    refs raw -∗ runtime w None ==∗ refs raw ∗ success_refs hold r ∗ runtime w (pending r).
  Hypothesis prepare : ∀ raw w f xs, plan w key raw = ForwardCall f xs ->
    refs raw -∗ runtime w None ==∗ hold f ∗ refs xs ∗ runtime w None ∗
      (∀ t err, hold f -∗ refs xs -∗ runtime t err ==∗ refs raw ∗ runtime t err).

  (* The closing obligation cannot assume any stability of the old
     lookup, nor that the result differs from the receiver or callee. *)
  Theorem tail_body :
    linked -∗ body (member_label member key).
  Proof.
    have start adapter raw :
      begin_body p (member_label member key) adapter raw =
        member_code member (ChooseCall key raw) by exact (member_start member key adapter raw).
    iIntros "#Hlink !>" (adapter raw w Hselect) "Ha Hraw [Ht Hw]".
    iIntros (ks Φ) "Hreturn". rewrite start.
    iApply (step (ChooseCall key raw) ks (w,None) with "Ht").
    { do 2 eexists. apply BeginTail. }
    iIntros (act u Hmove) "Ht".
    change (tail_step plan (ChooseCall key raw) (w,None) act u) in Hmove.
    inversion Hmove; subst. destruct (plan u key raw) as [r|f xs] eqn:Hplan.
    - iMod (direct _ _ _ Hplan with "Hraw Hw") as "(Hraw & Hout & Hw)".
      iModIntro. iApply "Hreturn". iExists u. iFrame. iPureIntro.
      apply (proj2 (member_tail plan p member key adapter raw u r u)). by rewrite Hplan.
    - iMod (prepare _ _ _ _ Hplan with "Hraw Hw") as "(Hf & Hxs & Hw & Hclose)".
      iModIntro. iPoseProof ("Hlink" $! f xs u with "Hf Hxs [$Ht $Hw]") as "Hrun".
      iApply ("Hrun" $! (member_slot member tt :: ks) Φ).
      iIntros (out) "H". iDestruct "H" as (last Hrun) "((Hf & Hxs & Hout) & Ht & Hu)".
      iApply (wp_tail_resume ks out last with "Ht"). iIntros "Ht".
      iMod ("Hclose" with "Hf Hxs Hu") as "[Hraw Hu]".
      iModIntro. iApply "Hreturn". iExists last. iFrame. iPureIntro.
      apply (proj2 (member_tail plan p member key adapter raw u out last)). by rewrite Hplan.
  Qed.
End Adapter.
