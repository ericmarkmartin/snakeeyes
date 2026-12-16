From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP
  ParticipantSum MemberWP RetryBinding FallbackControl FallbackRuns.

Section Adapter.
  Context {W L Id E Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable choose : W -> L -> list Id -> Id * option Id.
  Variable matches : E -> bool.
  Variable release : E -> W -> W -> Prop.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation service := (fallback_service choose matches release).
  Variable member : participant_embedding service (program_part p).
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
  Local Notation code := (member_code member).
  Local Notation slot := (member_slot member).
  Local Notation move := (fallback_step choose matches release).

  Lemma wp_deliver saved reply ks w Φ :
    retry_target matches saved reply = None ->
    token (w,pending reply) -∗
    (token (w,pending reply) ==∗ wp (Returning reply ks) Φ) -∗
    wp (Returning reply (slot saved :: ks)) Φ.
  Proof.
    iIntros (Htarget) "Ht H".
    iApply (wp_member_resume p member δ _ _ w with "Ht"). iIntros "Ht".
    iApply (step (InspectReply saved reply) ks (w,pending reply) with "Ht").
    { do 2 eexists. by apply DeliverStep. }
    iIntros (act after Hstep) "Ht".
    change (move (InspectReply saved reply) (w,pending reply) act after) in Hstep.
    inversion Hstep; subst; last congruence. by iApply "H".
  Qed.

  Lemma wp_invoke_saved g raw ks w Φ :
    linked -∗ hold g -∗ refs raw -∗ shared w None -∗
    (∀ out t, ⌜call m g raw w out t⌝ -∗ hold g -∗ refs raw -∗
      success_refs hold out -∗ shared t (pending out) ==∗ wp (Returning out ks) Φ) -∗
    wp (Executing (code (InvokeSaved g raw)) ks) Φ.
  Proof.
    iIntros "#Hlink Hg Hraw [Ht Hw] H".
    iApply (step (InvokeSaved g raw) ks (w,None) with "Ht").
    { do 2 eexists. apply BackupStep. }
    iIntros (act after Hstep) "Ht".
    change (move (InvokeSaved g raw) (w,None) act after) in Hstep.
    inversion Hstep; subst. iModIntro.
    iPoseProof ("Hlink" $! g raw after with "Hg Hraw [$Ht $Hw]") as "Hcall".
    iApply ("Hcall" $! (slot None :: ks) Φ). iIntros (out) "Hresult".
    iDestruct "Hresult" as (last Hrun) "((Hg & Hraw & Hout) & Ht & Hu)".
    iApply (wp_deliver None out ks last _ eq_refl with "Ht"). iIntros "Ht".
    by iApply ("H" with "[//] Hg Hraw Hout [$Ht $Hu]").
  Qed.

  Lemma wp_pair_result backup raw reply ks w Φ :
    linked -∗ supports_release release runtime -∗
    accepted_ref hold backup -∗ refs raw -∗ success_refs hold reply -∗ shared w (pending reply) -∗
    (∀ out t, ⌜finish_pair matches release (call m) (backup_slot backup raw) reply w out t⌝ -∗
       accepted_ref hold backup -∗ refs raw -∗ success_refs hold out -∗
       shared t (pending out) ==∗ wp (Returning out ks) Φ) -∗
    wp (Returning reply (slot (backup_slot backup raw) :: ks)) Φ.
  Proof.
    iIntros "#Hlink #Hrelease Hg Hraw Hvalue [Ht Hw] H".
    destruct (retry_target matches (backup_slot backup raw) reply) as [[[g xs] e]|] eqn:Htarget.
    2: { iApply (wp_deliver _ _ _ _ _ Htarget with "Ht"). iIntros "Ht".
         iApply ("H" with "[] Hg Hraw Hvalue [$Ht $Hw]"). iPureIntro.
         by rewrite /finish_pair Htarget. }
    destruct backup as [backup|], reply as [v|err]; try done.
    have Htest := Htarget. cbn [retry_target backup_slot] in Htest.
    destruct (matches err) eqn:Hmatched; last done. injection Htest as <- <- <-.
    iApply (wp_member_resume p member δ _ _ w with "Ht"). iIntros "Ht".
    iDestruct ("Hrelease" $! err w with "Hw") as "[%Hen Hrelease_step]".
    iApply (step (InspectReply (Some (backup,raw)) (Raised err)) ks (w,Some err) with "Ht").
    { destruct Hen as [t Ht]. do 2 eexists.
      exact (DiscardStep choose matches release w _ _ _ _ _ t Htarget Ht). }
    iIntros (act after Hstep) "Ht".
    change (move (InspectReply (Some (backup,raw)) (Raised err)) (w,Some err) act after) in Hstep.
    change (retry_target matches (Some (backup,raw)) (Raised err) = Some ((backup,raw),err))
      in Htarget.
    inversion Hstep as [| |a b c f ys exc t Hchoice Hclear|]; subst; first congruence.
    rewrite Htarget in Hchoice. injection Hchoice as <- <- <-.
    iMod ("Hrelease_step" with "[//]") as "Hu". iModIntro.
    iApply (wp_invoke_saved with "Hlink Hg Hraw [$Ht $Hu]").
    iIntros (out t Hrun) "Hg Hraw Hout Hw".
    iApply ("H" with "[] Hg Hraw Hout Hw"). iPureIntro.
    rewrite /finish_pair Htarget. by exists after.
  Qed.

  Variable key : L.
  Hypothesis reserve : ∀ w raw,
    let pair := choose w key raw in
    refs raw -∗ runtime w None ==∗
      hold pair.1 ∗ accepted_ref hold pair.2 ∗ refs raw ∗ runtime w None ∗
      (∀ t err, hold pair.1 -∗ accepted_ref hold pair.2 -∗ runtime t err ==∗ runtime t err).

  (* The saved fallback remains owned through the primary and through
     clearing its matched error, even if lookup would now choose a
     different function. Reuse both argument loans on the second call. *)
  Theorem fallback_body :
    supports_release release runtime -∗ linked -∗ body (member_label member key).
  Proof.
    have start adapter raw :
      begin_body p (member_label member key) adapter raw =
        code (CapturePair key raw) by exact (member_start member key adapter raw).
    iIntros "#Hrelease #Hlink !>" (adapter raw w Hsel) "Ha Hraw [Ht Hw]".
    iIntros (ks Φ) "Hreturn". rewrite start.
    iApply (step (CapturePair key raw) ks (w,None) with "Ht").
    { do 2 eexists. apply CaptureStep. }
    iIntros (act u Hmove) "Ht".
    change (move (CapturePair key raw) (w,None) act u) in Hmove. inversion Hmove; subst.
    iMod (reserve u raw with "Hraw Hw") as "(Hf & Hg & Hraw & Hw & Hclose)".
    pose pair := choose u key raw. iModIntro.
    iPoseProof ("Hlink" $! pair.1 raw u with "Hf Hraw [$Ht $Hw]") as "Hcall".
    iApply ("Hcall" $! (slot (backup_slot pair.2 raw) :: ks) Φ). iIntros (reply) "Hresult".
    iDestruct "Hresult" as (mid Hcall) "((Hf & Hraw & Hvalue) & Hmid)".
    iApply (wp_pair_result pair.2 raw reply ks mid
      with "Hlink Hrelease Hg Hraw Hvalue Hmid").
    iIntros (out t Hrest) "Hg Hraw Hout [Ht Hw]".
    iMod ("Hclose" with "Hf Hg Hw") as "Hw".
    iModIntro. iApply "Hreturn". iExists t. iFrame. iPureIntro.
    apply (proj2 (member_fallback choose matches release p member key adapter raw u out t)).
    by exists reply,mid.
  Qed.
End Adapter.
