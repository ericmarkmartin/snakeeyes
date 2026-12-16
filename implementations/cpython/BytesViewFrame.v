From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ternary Stack.
From SnakeEyes.CPython Require Import ReserveCells BytesViewCode.

Local Open Scope string_scope.

Record bytes_view_env := BytesViewEnv {
  bv_type_exc : loc; bv_value_exc : loc; bv_file : loc; bv_fmt : loc; bv_nul : loc;
  bv_start : loc; bv_length : loc; bv_size : loc; bv_set : loc; bv_feature : loc;
  bv_type : loc; bv_bad : loc; bv_format : loc; bv_strlen : loc
}.

Definition bytes_pointer_body e :=
  impl_PyBytes_AsString (bv_type_exc e) (bv_fmt e) (bv_feature e) (bv_type e) (bv_format e).

Definition bytes_status_body e :=
  impl_PyBytes_AsStringAndSize (bv_type_exc e) (bv_value_exc e) (bv_file e)
    (bv_fmt e) (bv_nul e) (bv_start e) (bv_length e) (bv_set e) (bv_feature e)
    (bv_type e) (bv_bad e) (bv_format e) (bv_strlen e).

Definition bytes_status_blocks e (a b c : loc) :=
  subst_stmt [("obj", val_of_loc a); ("s", val_of_loc b); ("len", val_of_loc c)] <$>
    f_code (bytes_status_body e).

Ltac bytes_view_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bytes_members e :=
    (fntbl_entry (bv_type e) impl_Py_TYPE ∗
      fntbl_entry (bv_feature e) impl_PyType_HasFeature)%I.

  Definition bytes_getters e :=
    (fntbl_entry (bv_start e) impl_PyBytes_AS_STRING ∗
      fntbl_entry (bv_length e) (impl_PyBytes_GET_SIZE (bv_size e)) ∗
      fntbl_entry (bv_size e) impl_Py_SIZE)%I.

  Definition bytes_status_post a b c Φ r :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ r)%I.

  Lemma wp_bytes_status_frame e api p s len Φ :
    fntbl_entry api (bytes_status_body e) -∗
    (∀ a b c, pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
      WPs Goto "#0" {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}) -∗
    WP call_three api p (val_of_loc s) len {{ Φ }}.
  Proof.
    iIntros "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc s; val_of_loc len] with "Hapi").
    - apply val_to_of_loc.
    - repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rem ? Hb Hrem]; subst.
      inversion Hrem as [|c ? last ? Hc Hlast]; subst. inversion Hlast; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (bytes_status_post a b c Φ). iSplitL.
      + by iApply ("Hbody" with "[$Ha] [$Hb] [$Hc]").
      + iIntros (v) "(Ha & Hb & Hc & Hout)". by iFrame.
  Qed.

  Lemma bytes_status_done a b c p s len Φ v :
    pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
    Φ v -∗ bytes_status_post a b c Φ v.
  Proof.
    iIntros "Ha Hb Hc Hout". iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_word with "Hb") as "Hb". iPoseProof (forget_word with "Hc") as "Hc".
    by iFrame.
  Qed.
End Frame.
