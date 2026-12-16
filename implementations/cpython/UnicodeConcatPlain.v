From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import FieldValidity SizeDispatch SequenceCheck TruthDispatch
  UnicodeJoinFrame UnicodeJoinTyped UnicodeEmpty UnicodeConcatSelect UnicodeConcat.
Require SnakeEyes.CPython.UnicodeAppendCode SnakeEyes.CPython.ProtocolCode.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Typed.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uc_regular_code api e rt :=
    (fntbl_entry api (uc_body e) ∗ fntbl_entry (uc_ensure e) (uc_ensure_body e) ∗
      fntbl_entry (uj_type (uc_common e)) UnicodeAppendCode.impl_Py_TYPE ∗
      fntbl_entry (uj_feature (uc_common e)) ProtocolCode.impl_PyType_HasFeature ∗
      fntbl_entry (uj_empty (uc_common e)) (UnicodeFromCode.impl_unicode_get_empty rt))%I.

  Definition uc_tags p q z t := (uj_pair p q t ∗ object_type z t)%I.
  Definition uc_types p q rt t flags := (uc_tags p q (empty_unicode rt) t ∗ type_flags t flags)%I.

  Lemma uc_tags_live p q z t :
    ⊢ valid_pointer (uc_tags p q z t) p ∗ valid_pointer (uc_tags p q z t) q ∗
      valid_pointer (uc_tags p q z t) z.
  Proof.
    iDestruct (uj_pair_live p q t) as "[#Hp #Hq]". iSplit.
    - iApply (valid_inside _ _ _ with "[] Hp"). by iIntros "!> [$ _]".
    - iSplit.
      + iApply (valid_inside _ _ _ with "[] Hq"). by iIntros "!> [$ _]".
      + iApply (valid_inside _ (object_type z t)); last iApply ptr_field_valid.
        by iIntros "!> [_ $]".
  Qed.

  (* Distinct addresses from the empty singleton rule out both early
     returns. The two inputs can still be the very same object. *)
  Theorem wp_client_concat_regular client api e rt (p q : loc) t flags Φ :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    fntbl_entry client (Code.impl_client_concat api) -∗ uc_regular_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uc_types p q rt t flags -∗ uc_regular e p q Φ -∗
    WP call_pair client p q {{ v, uc_types p q rt t flags ∗ Φ v }}.
  Proof.
    iIntros (Hflags Hpne Hqne) "Hclient (Hapi & Hensure & Htype & Hfeature & Hempty)
      Hrt (((Hp & Hq) & Hz) & Hflags) Hmore".
    iApply (wp_forward_pair with "Hclient").
    iApply (wp_uc_shortcuts _ _ _ _ (uc_types p q rt t flags ∗ uc_regular e p q Φ)%I
      with "Hapi Hensure [-]").
    - iApply (uc_checked_pair _ _ _ _ _ _ _ Hflags with "Htype Hfeature Hp Hq Hflags").
      iIntros "Hp Hq Hflags".
      iDestruct (uc_tags_live p q (empty_unicode rt) t) as "(#Ha & #Hb & #Hc)".
      iApply (uj_singleton with "Hempty Hrt Ha Hb Hc [$Hp $Hq $Hz]").
      iIntros "Htags". rewrite !bool_decide_false; try done. by iFrame.
    - iIntros (s) "Hargs Hs [Htags Hmore]".
      iPoseProof (wps_uc_regular with "Hargs Hs Hmore") as "Hrun".
      iApply (wps_wand with "Hrun"). iIntros (r) "[Hlocals Hout]". by iFrame.
  Qed.
End Typed.
