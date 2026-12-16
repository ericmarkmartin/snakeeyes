From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Stack BuildInput.
From SnakeEyes.CPython Require Import ReferenceWrappers Thread FormatError
  SysFormatBinding SysFormatFrame SysRoute.
Local Open Scope string_scope.

Section Body.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable ptr : O -> loc.
  Variable e : stream_symbols.

  (* Read TLS before taking the old exception. The worker consumes this
     very state, so the proof does not need a second runtime resource. *)
  Theorem wp_sys_format fn t key fp fmt va w err (Φ : unit -> iProp Σ) :
    fntbl_entry fn (stream_body e) -∗ thread_get runtime (stream_thread e) t -∗
    file_code runtime owned ptr e -∗ runtime w err -∗
    (runtime w err -∗ run (worker runtime owned ptr e t key fp) (fmt,va) Φ) -∗
    WP sys_format fn key fp (fmt,va) {{ _, Φ tt }}.
  Proof.
    iIntros "#Hfn #Hget #Hcode Hw Hrun".
    iPoseProof "Hcode" as "(_ & _ & _ & #Hphys)".
    iApply (wp_stream_frame with "Hfn"). iIntros (f) "Hinit".
    iDestruct "Hinit" as "(Hkey & Hfp & [%Hfmt Hfmt] & [%Hva Hva] & Hfile & Hu & Ht & Hm & He)".
    stream_jump. iApply (wps_get_thread with "Hget Hw Ht").
    iIntros (Ht) "Ht Hw". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "(Hrun Hw)"). iIntros (v) "H".
    iDestruct "H" as (saved [-> [p Hv]]) "H".
    iApply (wps_store _ _ _ PtrOp with "He"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (He) "He". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hfmt with "Hfmt"). iIntros "Hfmt".
    iApply (wp_ptr_local _ _ _ Hva with "Hva"). iIntros "Hva".
    iPoseProof (forget_pointer _ _ Hfmt with "Hfmt") as "Hfmt".
    iPoseProof (forget_pointer _ _ Hva with "Hva") as "Hva".
    iAssert (run (put e t) saved Φ -∗ slot (sf_thread f) t -∗ cleared f -∗
      WPs Goto "#1" {{ stream_blocks e f, returned f (λ _, Φ tt) }})%I
        with "[He Hfmt Hva]" as "Hrestore".
    { iIntros "Hput Ht Hdead".
      iApply (wps_restore e f t p saved with "Ht [He] Hdead Hfmt Hva [Hput]").
      - by iFrame.
      - iApply (run_wand with "Hput"). by iIntros ([]) "$". }
    iApply (wp_wand with "H"). iIntros (u) "H".
    iDestruct (inspect_result with "Hphys H") as ([msg|error]) "[Huval H]".
    - iDestruct "Huval" as "[%Hmsg #Hb]". destruct Hmsg as [-> Hnz].
      iApply (wps_message_test _ _ _ _ _ _ _ _ (val_to_of_loc (ptr msg)) with "[] Hm").
      { by iApply wp_if_precond_alloc. }
      iIntros (Hm) "Hm". rewrite decide_False; last by intros Heq; rewrite Heq in Hnz.
      iApply (wps_route runtime owned ptr e f t key fp msg (run (put e t) saved Φ)
        with "Hcode Hkey Hfile [Ht Hfp Hm Hu] H Hrestore").
      iFrame "Hfp Hu". by iFrame.
    - iDestruct "Huval" as %Hnull.
      iApply (wps_message_test _ _ _ _ _ _ _ _ Hnull with "[] Hm"); first iApply wp_if_precond_null.
      iIntros (Hm) "Hm". rewrite decide_True; last done. stream_jump.
      iPoseProof (forget_reference _ _ _ Hm Hnull with "Hm") as "Hm".
      iDestruct "Hkey" as "[%Hkey Hkey]". iDestruct "Hfp" as "[%Hfp Hfp]".
      iPoseProof (forget_pointer _ _ Hkey with "Hkey") as "Hkey".
      iPoseProof (forget_pointer _ _ Hfp with "Hfp") as "Hfp".
      iApply ("Hrestore" with "H [Ht] [Hkey Hfp Hfile Hu Hm]"); by iFrame.
  Qed.
End Body.
