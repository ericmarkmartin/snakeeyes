From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells TruthDispatch SizeDispatch SequenceCheck
  Payload UnicodeJoinFrame UnicodeAppendGuard UnicodeAppendTyped UnicodeResizeGuard
  UnicodeResizeEntry UnicodeResizeWorker.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.ProtocolCode
  SnakeEyes.CPython.UnicodeResizeCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition ur_code api e :=
    (fntbl_entry api (ur_body e) ∗
      fntbl_entry (uj_type (ur_common e)) UnicodeResizeCode.impl_Py_TYPE ∗
      fntbl_entry (uj_feature (ur_common e)) ProtocolCode.impl_PyType_HasFeature)%I.

  Definition ur_length_code api e :=
    (ur_code api e ∗ fntbl_entry (ur_worker e) (ur_worker_body e) ∗
      fntbl_entry (uj_length (ur_common e)) ContainerCode.impl_PyUnicode_GET_LENGTH)%I.

  Lemma ur_checked_request e pv p n P ok Φ :
    ua_operand (ur_common e) p P ok -∗ pointer_word pv p -∗ P -∗
    (pointer_word pv p -∗ P -∗ if negb ok || bool_decide (n < 0)
      then WP ur_bad_call e 1913 {{ _, Φ (i2v (-1) i32) }}
      else ur_call (ur_worker e) pv n Φ) -∗
    ur_request e pv n Φ.
  Proof.
    iIntros "[#Hvalid #Hcheck] Hslot HP Hnext".
    iAssert (loc_in_bounds pv 0) as "#Hv".
    { iDestruct "Hslot" as "[_ Hslot]". by iApply heap_mapsto_loc_in_bounds_0. }
    iAssert (loc_in_bounds p 0) as "#Hp".
    { by iDestruct ("Hvalid" with "HP") as "[$ _]". }
    iDestruct (loc_in_bounds_has_alloc_id with "Hv") as %[x Hx].
    iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[y Hy].
    have Hslotnz : bool_decide (pv = NULL_loc) = false by apply bool_decide_eq_false_2; intros ->.
    rewrite /ur_request Hslotnz.
    iExists p, P, ok. iFrame "Hslot HP".
    have Hlive : bool_decide (p = NULL_loc) = false by apply bool_decide_eq_false_2; intros ->.
    rewrite /ur_checked /ua_testable /ur_rejected Hlive.
    iFrame "Hp Hnext". by iIntros "!> _".
  Qed.

  Lemma wp_client_resize_checked client api e pv p nv n t flags Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api e -∗ pointer_word pv p -∗
    object_type p t -∗ type_flags t flags -∗
    (pointer_word pv p -∗ object_type p t -∗ type_flags t flags -∗
      if negb (feature flags (1 ≪ 28)) || bool_decide (n < 0)
      then WP ur_bad_call e 1913 {{ _, Φ (i2v (-1) i32) }}
      else ur_call (ur_worker e) pv n Φ) -∗
    WP call_index client pv nv {{ Φ }}.
  Proof.
    iIntros (Hnv) "Hclient [Hfn Htype] Hslot Hp Hflags Hnext".
    iApply (wp_forward_index _ _ _ _ _ _ Hnv with "Hclient").
    iApply (wp_PyUnicode_Resize _ _ _ _ _ _ Hnv with "Hfn").
    iApply (ur_checked_request _ _ _ _ (object_type p t ∗ type_flags t flags)%I
      (feature flags (1 ≪ 28)) with "[Htype] Hslot [$Hp $Hflags]").
    - iApply (ua_operand_from with "Htype"). iIntros "!> $". by iIntros "$".
    - iIntros "Hslot [Hp Hflags]". by iApply ("Hnext" with "Hslot Hp Hflags").
  Qed.

  Theorem wp_client_resize_measured client api e pv p nv n t flags old Φ :
    val_to_Z nv i64 = Some n -> feature flags (1 ≪ 28) = true -> 0 ≤ n ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    pointer_word pv p -∗ object_type p t -∗ type_flags t flags -∗ unicode_length p old -∗
    (pointer_word pv p -∗ object_type p t -∗ type_flags t flags -∗ unicode_length p old -∗
      if bool_decide (old = n) then Φ (i2v 0 i32) else ur_changed e pv p n Φ) -∗
    WP call_index client pv nv {{ Φ }}.
  Proof.
    iIntros (Hv Htext Hn) "Hclient (Hcode & Hworker & Hlen) Hslot Hp Hflags Hold Hnext".
    iApply (wp_client_resize_checked _ _ _ _ _ _ _ _ _ _ Hv with
      "Hclient Hcode Hslot Hp Hflags"). iIntros "Hslot Hp Hflags".
    have Hpos : bool_decide (n < 0) = false by apply bool_decide_eq_false_2; lia.
    rewrite Htext Hpos.
    iIntros (v Hnv). iApply (wp_unicode_resize _ _ _ _ _ _ Hnv with "Hworker").
    iExists p, old, (unicode_length p old). iFrame "Hslot Hold".
    iSplitL "Hlen"; first by iApply read_PyUnicode_GET_LENGTH.
    iIntros "Hslot Hold". by iApply ("Hnext" with "Hslot Hp Hflags Hold").
  Qed.
End Client.
