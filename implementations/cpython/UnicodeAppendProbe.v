From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import TruthDispatch SizeDispatch TypeChecks Probe
  Increment CountWord UnicodeState UnicodeFlags UnicodeClass CharKind UnicodeModifiable
  UnicodeJoinFrame UnicodeJoinProbe UnicodeAppendChoice UnicodeAppendTests.
Require SnakeEyes.CPython.UnicodeDataCode SnakeEyes.CPython.UnicodeCharCode
  SnakeEyes.CPython.ProtocolCode.

Local Open Scope Z_scope.

Definition ua_may_edit u t s c d :=
  ua_decision (modifiable u s) (same_type t (mo_base u))
    (class_kind c) (class_kind d) (class_ascii c) (class_ascii d).

Section Probe.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition ua_probe_code e u :=
    (modify_entries u (ua_modifiable e) ∗
      fntbl_entry (uj_type (ua_common e)) ProtocolCode.impl_Py_TYPE ∗
      fntbl_entry (ua_exact e) (ProtocolCode.impl_Py_IS_TYPE (uj_type (ua_common e))) ∗
      fntbl_entry (ua_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      fntbl_entry (ua_ascii e) UnicodeDataCode.impl_snakeeyes_unicode_ascii)%I.

  Definition ua_probes p q s t bits R :=
    (modify_fields p s ∗ object_type q t ∗ state_byte q bits ∗ R)%I.

  Lemma ua_ascii_from api p P bits c :
    flag_bit bits 6 = bool_to_Z (class_ascii c) ->
    state_access p bits P -∗ fntbl_entry api UnicodeDataCode.impl_snakeeyes_unicode_ascii -∗
    uj_value P (call_ptr api p) u32 (bool_to_Z (class_ascii c)).
  Proof.
    iIntros (Ha). iIntros "#Hopen #Hfn !>" (Φ) "HP Hnext".
    iPoseProof (wp_snakeeyes_unicode_ascii_from with "Hopen Hfn HP") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv HP]".
    iApply ("Hnext" with "[] HP"). by rewrite -Ha.
  Qed.

  Lemma ua_shared_guard e u p q n :
    n ≠ 1 -> unique_entries u (ua_modifiable e) -∗
    ua_can_extend e p q (low_count p n ∗ upper_half p) false.
  Proof.
    iIntros (Hshared) "Hcode". iApply ua_no_change.
    by iApply (read_unicode_shared _ _ _ _ Hshared with "Hcode").
  Qed.

  Lemma ua_probe_guard e u p q s t bits c d R :
    ua_type e = mo_base u ->
    flag_bit (wi_byte s) 6 = bool_to_Z (class_ascii c) -> kind_bits (wi_byte s) = class_kind c ->
    flag_bit bits 6 = bool_to_Z (class_ascii d) -> kind_bits bits = class_kind d ->
    ua_probe_code e u -∗ valid_pointer R (wi_type s) -∗
    valid_pointer R t -∗ valid_pointer R (mo_base u) -∗
    ua_can_extend e p q (ua_probes p q s t bits R) (ua_may_edit u t s c d).
  Proof.
    iIntros (Hbase Hx Hc Hy Hd) "(#Hmodify & #Htype & #Hexact & #Hkind & #Hascii) #Hl #Hr #Hbase".
    iAssert (state_access p (wi_byte s) (ua_probes p q s t bits R)) as "#Hleft".
    { iIntros "!> [(Hn & Hu & Hhash & Hstate & HtypeL) Hrest]".
      iDestruct "Hstate" as (z v Hv) "Hv". iExists z, v. iFrame "Hv". iSplit; first done.
      iIntros "Hv". iFrame "Hn Hu Hhash HtypeL Hrest". iExists z, v. by iFrame. }
    iAssert (state_access q bits (ua_probes p q s t bits R)) as "#Hright".
    { iIntros "!> (Hfields & HtypeR & Hstate & HR)".
      iDestruct "Hstate" as (z v Hv) "Hv". iExists z, v. iFrame "Hv". iSplit; first done.
      iIntros "Hv". iFrame "Hfields HtypeR HR". iExists z, v. by iFrame. }
    iApply ua_from_checks.
    - iPoseProof (read_unicode_modifiable _ _ p s with "Hmodify Hl Hbase") as "#Hread".
      iApply (flag_access with "[] Hread"). iIntros "!> ($ & Ht & Hs & $) [Hf HR]". by iFrame.
    - iIntros "!> _". rewrite Hbase.
      iPoseProof (read_Py_IS_TYPE _ _ q with "Hr Hbase Htype Hexact") as "#Hread".
      iApply (flag_access with "[] Hread"). iIntros "!> (Hf & $ & Hs & $) [Ht HR]". by iFrame.
    - iIntros "!> _". iSplit.
      + by iApply (uj_width_from _ _ _ _ _ Hc with "Hleft Hkind").
      + by iApply (uj_width_from _ _ _ _ _ Hd with "Hright Hkind").
    - iIntros "!> _". iSplit.
      + by iApply (ua_ascii_from _ _ _ _ _ Hx with "Hleft Hascii").
      + iIntros "!> _". by iApply (ua_ascii_from _ _ _ _ _ Hy with "Hright Hascii").
  Qed.
End Probe.
