From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract StreamWrite.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReferenceWrappers FormatError SysFormatBinding SysFormatFrame.
Local Open Scope string_scope.

(* This subgraph is entered with either the lookup error or the error
   from write. Both are cleared before acquiring the UTF-8 view. *)
Section Fallback.
  Context `{!refinedcG Σ} {O E : Type}.
  Variable ptr : O -> loc.
  Variable e : stream_symbols.
  Variable f : stream_frame.

  Definition route_slots t fp msg :=
    (slot (sf_thread f) t ∗ slot (sf_output f) fp ∗
     slot (sf_message f) (ptr msg) ∗ sf_utf8 f ↦|void*|)%I.

  Lemma wps_fallback t fp msg (Q : api_result unit E -> iProp Σ) Ψ :
    route_slots t fp msg -∗
    run (reset e t) tt (λ _, run (recover (cache ptr e) (raw e fp)) msg Q) -∗
    (∀ out, Q out -∗ route_slots t fp msg -∗
      WPs Goto "#3" {{ stream_blocks e f, Ψ }}) -∗
    WPs Goto "#4" {{ stream_blocks e f, Ψ }}.
  Proof.
    iIntros "([%Ht Ht] & [%Hfp Hfp] & [%Hm Hm] & Hu) Hreset Hnext".
    stream_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Hreset"). iIntros (u) "Hcache".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply (wp_wand with "Hcache"). iIntros (v) "H".
    iDestruct "H" as ([[p bytes]|err]) "[Hv H]".
    - iDestruct "Hv" as "[%Hv #Hb]". destruct Hv as [-> Hnz].
      iApply (wps_message_test _ _ _ _ _ _ _ _ (val_to_of_loc p) with "[] Hu").
      { by iApply wp_if_precond_alloc. }
      iIntros (Hu) "Hu". rewrite decide_False; last by intros ->.
      stream_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hu with "Hu"). iIntros "Hu".
      iApply (wp_ptr_local _ _ _ Hfp with "Hfp"). iIntros "Hfp".
      iApply (wp_wand with "H"). iIntros (ignored) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iPoseProof (forget_pointer _ _ Hu with "Hu") as "Hu".
      iApply ("Hnext" $! (Returned tt) with "H"). rewrite /route_slots /slot. by iFrame.
    - iDestruct "Hv" as %Hv.
      iApply (wps_message_test _ _ _ _ _ _ _ _ Hv with "[] Hu"); first iApply wp_if_precond_null.
      iIntros (Hu) "Hu". rewrite decide_True; last done. stream_jump.
      iPoseProof (forget_reference _ _ _ Hu Hv with "Hu") as "Hu".
      iApply ("Hnext" $! (Raised err) with "H"). rewrite /route_slots /slot. by iFrame.
  Qed.
End Fallback.
