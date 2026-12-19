From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack Ssize.
From SnakeEyes.CPython Require Import Payload ReserveCells VectorDictFrame DictCountCode DictCount
  KeywordProtocol StackUnpackFrame StackUnpackSize.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition su_oom_stmt e f :=
  (expr: Call (Val (su_oom e)) [@{expr} use{PtrOp} (Val (su_thread f)) ];
   Return (NULL))%E.

Section Guard.
  Context `{!refinedcG Σ}.

  Definition su_report e t (Φ : val -> iProp Σ) :=
    (WP call_ptr (su_oom e) t {{ _, Φ (val_of_loc NULL_loc) }})%I.

  (* Both overflow and a failed allocation report the error with the
     caller's thread state. Neither writes the names output. *)
  Lemma wps_su_oom dict e f t src n k slot Φ :
    su_params f t src n k slot -∗ su_temps f -∗ su_report e t Φ -∗
    WPs su_oom_stmt e f {{ su_blocks dict e f, su_post f Φ }}.
  Proof.
    iIntros "[[%Ht Ht] Hargs] Htmp Hoom". rewrite /su_oom_stmt.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Hoom"). iIntros (v) "Hnull".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iFrame "Htmp Hnull". iApply (su_forget f t src n k slot). by iFrame.
  Qed.

  Definition su_space f :=
    (su_max f ↦|it_layout i64| ∗ su_names f ↦|void*| ∗
     su_stack f ↦|void*| ∗ su_copy_vars f)%I.

  Definition su_allocate dict e t src k slot n (m : nat) Φ :=
    (∀ f, su_params f t src n k slot -∗ number (su_nkw f) m -∗ su_space f -∗
      WPs Goto "#1" {{ su_blocks dict e f, su_post f Φ }})%I.

  Lemma wp_su_guard dict e t src v k slot n (m : nat) Φ :
    val_to_Z v i64 = Some (Z.of_nat n) ->
    fntbl_entry (vk_unpack dict) (su_body dict e) -∗
    fntbl_entry (vk_size dict) impl_PyDict_GET_SIZE -∗
    dict_size k m -∗
    (dict_size k m -∗ if su_over n m then su_report e t Φ
      else su_allocate dict e t src k slot n m Φ) -∗
    WP kw_unpack_call dict t src v k slot {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hget Hdict Hnext".
    iApply (wp_su_frame _ _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f) "(Ht & Ha & Hn & [%Hk Hk] & Ho) (Hmax & Hm & Htmp)".
    su_jump. wps_bind.
    iPoseProof (read_PyDict_GET_SIZE _ k (Z.of_nat m) with "Hget") as "#Hsize".
    iPoseProof (read_size_call _ _ _ _ _ Hk with "Hsize") as "#Hload".
    iApply ("Hload" with "[$Hk $Hdict]"). iIntros (r Hr) "[Hk Hdict]".
    iSpecialize ("Hnext" with "Hdict").
    iApply (wps_store _ _ _ (IntOp i64) with "Hm"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (Hm) "Hm". wps_bind. iApply wp_su_limit. iIntros (u Hu).
    iApply (wps_store _ _ _ (IntOp i64) with "Hmax"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hmax) "Hmax". wps_bind.
    iApply (wp_su_over _ _ _ n m with "Hn [Hm] [Hmax]").
    - iExists r. by iFrame.
    - iExists u. by iFrame.
    - iIntros "Hn Hm Hmax".
      iAssert (su_params f t src n k slot) with "[Ht Ha Hn Hk Ho]" as "Hparams".
      { by iFrame. }
      destruct (su_over n m).
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. su_jump.
        iPoseProof (number_layout with "Hm") as "Hm".
        by iApply (wps_su_oom with "Hparams [$Hmax $Hm $Htmp] Hnext").
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. su_jump.
        by iApply ("Hnext" with "Hparams Hm [$Hmax $Htmp]").
  Qed.
End Guard.
