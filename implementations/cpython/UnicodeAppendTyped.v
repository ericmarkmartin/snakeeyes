From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import Fields ReserveCells SizeDispatch SequenceCheck TruthDispatch
  FieldValidity UnicodeJoinFrame UnicodeJoinGuard UnicodeJoinTyped UnicodeEmpty
  UnicodeAppendFrame UnicodeAppendGuard UnicodeAppendReport UnicodeAppendArguments
  UnicodeAppendStore UnicodeAppendSelect.
Require SnakeEyes.CPython.UnicodeAppendCode SnakeEyes.CPython.ProtocolCode.
Require SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Typed.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (Φ : val -> iProp Σ) (K : loc -> iProp Σ).

  Definition ua_type_code u :=
    (fntbl_entry (uj_type u) UnicodeAppendCode.impl_Py_TYPE ∗
     fntbl_entry (uj_feature u) ProtocolCode.impl_PyType_HasFeature)%I.

  Definition ua_operand u p P ok :=
    (valid_pointer P p ∗ uj_check u p P ok)%I.

  (* P can expose the same header for both tests, two distinct
     headers with a common type or separate types such as subtypes. *)
  Lemma ua_operand_from u p P t flags :
    ua_type_code u -∗
    (□ (P -∗ (object_type p t ∗ type_flags t flags) ∗
       ((object_type p t ∗ type_flags t flags) -∗ P))) -∗
    ua_operand u p P (feature flags (1 ≪ 28)).
  Proof.
    iIntros "[Htype Hflag] #Hloan". iSplit.
    - iApply (valid_inside _ (object_type p t)); last iApply ptr_field_valid.
      iIntros "!> HP". by iDestruct ("Hloan" with "HP") as "[[$ _] _]".
    - iApply (uj_check_loan with "Hloan").
      iApply (uj_check_from with "Hflag"). by iApply wp_Py_TYPE.
  Qed.

  Lemma ua_checked_args e pv p q P left right K Φ :
    ua_operand (ua_common e) p P left -∗ ua_operand (ua_common e) q P right -∗
    pointer_word pv p -∗ P -∗
    (pointer_word pv p -∗ P -∗
      if negb left || negb right then ua_report e BadOperands (ua_cleanup e pv Φ) else K p) -∗
    ua_args e pv q K Φ.
  Proof.
    iIntros "[#Hx #Hl] [#Hy #Hr] Hslot HP Hnext".
    iAssert (loc_in_bounds pv 0) as "#Hv".
    { iDestruct "Hslot" as "[_ Hslot]". by iApply heap_mapsto_loc_in_bounds_0. }
    iAssert (loc_in_bounds p 0) as "#Hp".
    { by iDestruct ("Hx" with "HP") as "[$ _]". }
    iAssert (loc_in_bounds q 0) as "#Hq".
    { by iDestruct ("Hy" with "HP") as "[$ _]". }
    iDestruct (loc_in_bounds_has_alloc_id with "Hv") as %[x Hx].
    iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[y Hy].
    iDestruct (loc_in_bounds_has_alloc_id with "Hq") as %[z Hz].
    have Hbad : ua_either p q = false by rewrite /ua_either !bool_decide_false; try done; intros ->.
    rewrite /ua_args bool_decide_false; last by intros ->.
    iExists p, P, left, right. iFrame "Hslot HP".
    rewrite /ua_rejected Hbad. iFrame "Hnext".
    rewrite /ua_checks /ua_testable !bool_decide_false; try by intros ->.
    iFrame "Hq". iSplit; first by iIntros "!> _". iSplit; by iIntros "!> _".
  Qed.

  Lemma wp_ua_pair api e rt pv p q P R Φ :
    fntbl_entry api (ua_body e) -∗
    fntbl_entry (uj_empty (ua_common e)) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_operand (ua_common e) p P true -∗ ua_operand (ua_common e) q P true -∗
    valid_pointer P (empty_unicode rt) -∗ pointer_word pv p -∗ P -∗
    (pointer_word pv p -∗ P -∗
      if bool_decide (p.2 = (empty_unicode rt).2) then ua_take e pv p q (Φ VOID)
      else if bool_decide (q.2 = (empty_unicode rt).2) then Φ VOID else R) -∗
    (∀ s, ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗ R -∗
      WPs Goto "#4" {{ ua_blocks e s, ua_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hapi Hempty Hrt #Hleft #Hright #Hz Hslot HP Hpick Hnext".
    iApply (wp_ua_shortcuts _ _ _ _ (λ r, ⌜r = p⌝ ∗ R)%I with "Hapi [-Hnext]").
    - iApply (ua_checked_args with "Hleft Hright Hslot HP"). iIntros "Hslot HP".
      iPoseProof "Hleft" as "[#Hx _]". iPoseProof "Hright" as "[#Hy _]".
      iApply (uj_singleton with "Hempty Hrt Hx Hy Hz HP"). iIntros "HP".
      iSpecialize ("Hpick" with "Hslot HP"). repeat case_bool_decide; by iFrame.
    - iIntros (s r) "Hside Hargs Htemps [-> HR]". by iApply ("Hnext" with "Hside Hargs Htemps HR").
  Qed.
End Typed.
