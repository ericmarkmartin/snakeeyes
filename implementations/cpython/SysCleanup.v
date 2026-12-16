From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode SysFormatBinding
  SysFormatFrame SysFallback.
Local Open Scope string_scope.

Section Cleanup.
  Context `{!refinedcG Σ} {O : Type}.
  Variable ptr : O -> loc.
  Variable e : stream_symbols.

  Definition file_address (file : option O) :=
    match file with Some x => ptr x | None => NULL_loc end.
  Definition file_live (file : option O) : iProp Σ :=
    match file with
    | Some x => ⌜(ptr x).2 ≠ 0⌝ ∗ loc_in_bounds (ptr x) 0
    | None => emp
    end%I.
  Definition drop_file (file : option O) (Q : iProp Σ) :=
    match file with Some x => run (drop ptr e) x (λ _, Q) | None => Q end.

  (* The XDECREF at the join uses the actual lookup result. The null
     path has no ownership obligation and makes no deallocator call. *)
  Lemma wp_drop_file file v Q :
    val_to_loc v = Some (file_address file) ->
    fntbl_entry (stream_xdec e) (impl_Py_XDECREF (stream_dec e)) -∗
    file_live file -∗ drop_file file Q -∗
    WP Call (Val (stream_xdec e)) [Val v] {{ _, Q }}.
  Proof.
    iIntros (Hv) "Hx Hlive H". destruct file as [x|].
    - iDestruct "Hlive" as "[%Hnz #Hb]". change (val_to_loc v = Some (ptr x)) in Hv.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Heq]]; last by rewrite Heq in Hnz.
      iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hx []").
      { by iApply wp_if_precond_alloc. }
      rewrite decide_False; last by intros Heq; rewrite Heq in Hnz. iExact "H".
    - iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hx []"); first iApply wp_if_precond_null.
      by rewrite decide_True.
  Qed.

  Lemma wps_cleanup f t fp msg file v Q Ψ :
    fntbl_entry (stream_xdec e) (impl_Py_XDECREF (stream_dec e)) -∗
    route_slots ptr f t fp msg -∗ sf_key f ↦|void*| -∗
    local_ref (sf_file f) (file_address file) v -∗ file_live file -∗
    drop_file file (run (drop ptr e) msg (λ _, Q)) -∗
    (Q -∗ slot (sf_thread f) t -∗ cleared f -∗ WPs Goto "#1" {{ stream_blocks e f, Ψ }}) -∗
    WPs Goto "#3" {{ stream_blocks e f, Ψ }}.
  Proof.
    iIntros "#Hx (Ht & [%Hfp Hfp] & [%Hm Hm] & Hu) Hkey [%Hf Hf] Hlive Hdrop Hnext".
    destruct Hf as [Hf Hv]. stream_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_reference_load _ _ _ _ Hf Hv with "Hf"). iIntros "Hf".
    iApply (wp_cast_loc _ _ (file_address file)); first done. iNext.
    iPoseProof (wp_drop_file file v _ Hv with "Hx Hlive Hdrop") as "H".
    iApply (wp_wand with "H"). iIntros (r) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply (wp_cast_loc _ _ (ptr msg)); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "H"). iIntros (u) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iPoseProof (forget_pointer _ _ Hfp with "Hfp") as "Hfp".
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
    iPoseProof (forget_reference _ _ _ Hf Hv with "Hf") as "Hf".
    iApply ("Hnext" with "H Ht"). by iFrame.
  Qed.
End Cleanup.
