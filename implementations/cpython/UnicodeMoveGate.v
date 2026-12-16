From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck FieldValidity TypeChecks
  Probe UnicodeState UnicodeFlags CharKind UnicodeClass UnicodeNewFrame UnicodePayload
  UnicodeModifiable UnicodeJoinFrame UnicodeJoinMaximum UnicodeJoinProbe UnicodeJoinSource
  UnicodeJoinText UnicodeAppendChoice UnicodeAppendTests UnicodeAppendProbe UnicodeMovePrivate.

Local Open Scope Z_scope.

(* For a modifiable left and an exact right, CPython's pair of
   width and ASCII tests decides whether the same layout suffices.
   Latin-1 occupies one byte too, but lacks the short ASCII header. *)
Lemma um_decide c d :
  ua_decision true true (class_kind c) (class_kind d) (class_ascii c) (class_ascii d) = true
    ↔ join_class c d = c.
Proof. by destruct c, d; split; intros; first [done|discriminate]. Qed.

Section Gate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition um_test p new c a q y flags :=
    ((uj_plain token new p c a ∗ type_flags (nu_type new) flags) ∗
      object_type q (nu_type new) ∗ uj_source q y)%I.

  Lemma um_gate env m p new c a q y flags :
    nu_type new = mo_base m -> ua_type env = nu_type new -> ui_shape y ->
    join_class c (ui_class y) = c ->
    ua_probe_code env m -∗ ua_can_extend env p q (um_test p new c a q y flags) true.
  Proof.
    iIntros (Hty Hbase [Hy [Hd _]] Hfits).
    rewrite -(proj2 (um_decide c (ui_class y)) Hfits).
    iIntros "(#Hmodify & #Htype & #Hexact & #Hkind & #Hascii)".
    have Hx : flag_bit (class_state c) 6 = bool_to_Z (class_ascii c) by destruct c.
    have Hc : kind_bits (class_state c) = class_kind c by destruct c.
    iAssert (state_access p (class_state c) (um_test p new c a q y flags)) as "#Hleft".
    { iIntros "!> [[(%Ht & Hticket & Hrecord & Hdata) Hflags] Hrest]".
      iDestruct (state_access_initialized with "Hrecord") as (z v Hv) "[Hv Hclose]".
      iExists z, v. iFrame "Hv". iSplit; first done. iIntros "Hv".
      iPoseProof ("Hclose" with "Hv") as "Hrecord". by iFrame. }
    iAssert (state_access q (ui_bits y) (um_test p new c a q y flags)) as "#Hright".
    { iIntros "!> (Howned & Htag & %Hs & Hlen & Hstate & Hrest)".
      iDestruct "Hstate" as (z v Hv) "Hv". iExists z, v. iFrame "Hv". iSplit; first done.
      iIntros "Hv". iFrame "Howned Htag Hlen Hrest". iSplit; first done.
      iExists z, v. by iFrame. }
    iApply ua_from_checks.
    - iPoseProof (read_um_private token _ _ p new c a flags Hty with "Hmodify") as "#Hread".
      iApply (flag_access with "[] Hread"). by iIntros "!> [$ Hrest] HP"; iFrame.
    - iIntros "!> _". rewrite Hbase.
      iPoseProof (read_Py_IS_TYPE _ _ q (nu_type new) (nu_type new) (type_flags (nu_type new) flags)
        with "[] [] Htype Hexact") as "#Hread"; [iApply int_field_valid|iApply int_field_valid|].
      iEval (rewrite /same_type bool_decide_eq_true_2; last done) in "Hread".
      iApply (flag_access with "[] Hread").
      iIntros "!> [[Hobj $] [$ Hsource]] [Htag Hflags]". by iFrame.
    - iIntros "!> _". iSplit.
      + by iApply (uj_width_from _ _ _ _ _ Hc with "Hleft Hkind").
      + by iApply (uj_width_from _ _ _ _ _ Hd with "Hright Hkind").
    - iIntros "!> _". iSplit.
      + by iApply (ua_ascii_from _ _ _ _ _ Hx with "Hleft Hascii").
      + iIntros "!> _". by iApply (ua_ascii_from _ _ _ _ _ Hy with "Hright Hascii").
  Qed.
End Gate.
