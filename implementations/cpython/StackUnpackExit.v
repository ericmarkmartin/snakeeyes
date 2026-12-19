From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize Ternary Branch CString.
From SnakeEyes.CPython Require Import BufferRequest VectorDictFrame ReserveCells
  StackUnpackFrame StackUnpackStart StackUnpackMask.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition su_bad_text := abstract_bytes "keywords must be strings".

Section Exit.
  Context `{!refinedcG Σ}.

  Definition su_bad_fields e exc :=
    (⌜has_layout_loc (su_type_error e) void*⌝ ∗
      ∃ q r, su_type_error e ↦{q} val_of_loc exc ∗
        cstring_fraction (su_message e) r su_bad_text)%I.

  Definition su_reject e t (R : iProp Σ) :=
    (∃ exc, su_bad_fields e exc ∗ (su_bad_fields e exc -∗
      WP call_three (su_error e) t (val_of_loc exc) (su_message e) {{ _, R }}))%I.

  (* A valid names tuple is published through the out parameter.
     On a bad key this slot is left intact. The error is set before
     disposing of the whole vector, including entries after that key. *)
  Definition su_outcome dict e t slot array names (n : nat) (ok : bool) (Φ : val -> iProp Σ) :=
    (if ok then (slot ↦|void*| ∗ (slot ↦ val_of_loc names -∗ Φ (val_of_loc array)))%I
     else su_reject e t (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat n)⌝ -∗
       WP call_three (vk_free dict) array v names {{ _, Φ (val_of_loc NULL_loc) }}))%I.

  Lemma su_close f t src k slot n array names :
    su_running f t src k slot n array names -∗ su_copy_vars f -∗
    su_args_clear f ∗ su_temps f.
  Proof.
    iIntros "(Hparams & Hm & Hmax & Hnames & Hstack) Htmp".
    iPoseProof (su_forget with "Hparams") as "$".
    iPoseProof (forget_word with "Hnames") as "Hnames".
    iPoseProof (forget_word with "Hstack") as "Hstack". by iFrame.
  Qed.

  Lemma wps_su_exit dict e f t src k slot n array names ok Φ :
    su_running f t src k slot n array names -∗ su_copy_vars f -∗
    su_outcome dict e t slot array names n ok Φ -∗
    WPs Goto (if ok then "#12" else "#11") {{ su_blocks dict e f, su_post f Φ }}.
  Proof.
    destruct ok; iIntros
      "(([%Ht Ht] & Ha & Hn & Hk & [%Ho Ho]) & Hm & Hmax & [%Hnames Hnames] & [%Hs Hs]) Htmp Hout".
    - iDestruct "Hout" as "[Hslot Hnext]". su_jump. su_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Hnames with "Hnames"). iIntros "Hnames".
      set u := val_of_loc names. wps_bind.
      iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
      iIntros "_ Hslot". wps_bind.
      iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs". iApply wps_return.
      iPoseProof (su_close f t src k slot n array names with
        "[Ht Ha Hn Hk Ho Hm Hmax Hnames Hs] Htmp") as "[Hargs Htemps]"; first by iFrame.
      iFrame "Hargs Htemps". by iApply "Hnext".
    - iDestruct "Hout" as (exc) "[[%He Hfields] Hreport]".
      iDestruct "Hfields" as (q r) "[Hcell Htext]".
      su_jump. rewrite /AddrOf. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_deref with "Hcell");
        [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc. iApply @wp_value.
      iApply (wp_wand with "(Hreport [Hcell Htext])").
      { iSplit; first done. iExists q, r. by iFrame. }
      iIntros (ignored) "Hrelease". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iDestruct "Hn" as (v [Hn Hv]) "Hn".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
      iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
      iApply (wp_ptr_local _ _ _ Hnames with "Hnames"). iIntros "Hnames".
      iApply (wp_wand with "(Hrelease [])"); first done. iIntros (ret) "Hpost".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iAssert (number (su_nargs f) n) with "[Hn]" as "Hn"; first by iExists v; iFrame.
      iPoseProof (su_close f t src k slot n array names with
        "[Ht Ha Hn Hk Ho Hm Hmax Hnames Hs] Htmp") as "[Hargs Htemps]"; first by iFrame.
      by iFrame.
  Qed.
End Exit.
