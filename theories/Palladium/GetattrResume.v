From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP StackNative
  ParticipantSum MemberWP RetryBinding GetattrService.

Section Cleanup.
  Context {Σ : gFunctors} {W E : Type}.
  Variable missing : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.

  Definition clear_matched :=
    (□ ∀ e w, ⌜missing e = true⌝ -∗ runtime w (Some e) -∗ ⌜∃ t, clear e w t⌝ ∗
      ∀ t, ⌜clear e w t⌝ ==∗ runtime t None)%I.

  Lemma clear_matched_release :
    supports_release clear runtime -∗ clear_matched.
  Proof. iIntros "#H !>" (e w _) "Herror". by iApply "H". Qed.
End Cleanup.

Section Reply.
  Context {W Id E Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable reader : W -> Id.
  Variable missing : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable arity : list Id -> W -> E -> W -> Prop.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation service := (AttrService.service reader missing clear arity).
  Variable member : participant_embedding service (program_part p).
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable δ : gname.
  Local Notation shared := (physical δ runtime).
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation advance := (wp_member_step p member δ).
  Local Notation slot := (member_slot member).
  Local Notation move := (AttrService.step reader missing clear arity).

  (* Keep the optional third argument across both the nested lookup
     and all outcomes of a matched exception's release. Only an
     actual miss copies it into an independent result reference. *)
  Lemma wp_getattr_reply saved reply ks w Φ :
    clear_matched missing clear runtime -∗ copy_reference runtime hold -∗
    accepted_ref hold saved -∗ success_refs hold reply -∗ shared w (pending reply) -∗
    (∀ out t, ⌜AttrService.finish missing clear saved reply w out t⌝ -∗
      accepted_ref hold saved -∗ success_refs hold out -∗ shared t (pending out) ==∗
      wp (Returning out ks) Φ) -∗
    wp (Returning reply (slot saved :: ks)) Φ.
  Proof.
    iIntros "#Hclear #Hcopy Hd Hvalue [Ht Hw] H".
    iApply (wp_member_resume p member δ _ _ w with "Ht"). iIntros "Ht".
    destruct (AttrService.recover missing saved reply) as [[d e]|] eqn:Htarget.
    2: { iApply (advance (AttrService.Resume saved reply) ks (w,pending reply) with "Ht").
         { do 2 eexists. by apply AttrService.Forward. }
         iIntros (act u Hmove) "Ht".
         change (move (AttrService.Resume saved reply) (w,pending reply) act u) in Hmove.
         inversion Hmove; subst; last congruence.
         iApply ("H" with "[] Hd Hvalue [$Ht $Hw]").
         by iPureIntro; rewrite /AttrService.finish Htarget. }
    destruct saved as [backup|], reply as [value|err]; try done.
    have Htest := Htarget. rewrite /AttrService.recover in Htest.
    destruct (missing err) eqn:Hmatch; last done. injection Htest as <- <-.
    iDestruct ("Hclear" $! err w with "[//] Hw") as "[%Hen Hrelease]".
    iApply (advance (AttrService.Resume (Some backup) (Raised err)) ks (w,Some err) with "Ht").
    { destruct Hen as [t Ht]. do 2 eexists.
      exact (AttrService.UseDefault reader missing clear arity _ _ _ _ _ t Htarget Ht). }
    iIntros (act u Hmove) "Ht".
    change (move (AttrService.Resume (Some backup) (Raised err)) (w,Some err) act u) in Hmove.
    inversion Hmove as [| | |s v b y a t Hchoice Hnext]; subst; first congruence.
    rewrite Htarget in Hchoice. injection Hchoice as <- <-.
    iMod ("Hrelease" with "[//]") as "Hu".
    iMod ("Hcopy" $! backup u with "Hd Hu") as "(Hd & Hresult & Hu)".
    iApply ("H" $! (Returned backup) u with "[] Hd Hresult [$Ht $Hu]").
    by iPureIntro; rewrite /AttrService.finish Htarget.
  Qed.
End Reply.
