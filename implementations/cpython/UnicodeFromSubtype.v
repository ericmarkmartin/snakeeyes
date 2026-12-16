From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields FieldValidity SizeDispatch SequenceCheck
  TruthDispatch TypeChecks UnicodeJoinFrame UnicodeJoinGuard UnicodeFromObject
  UnicodeCloneMove UnicodeClone.
Require SnakeEyes.CPython.UnicodeAppendCode SnakeEyes.CPython.ProtocolCode.
Require SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Subtype.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uf_subtype_entries e f g :=
    (fntbl_entry (uc_from e) (uf_body e f) ∗
      fntbl_entry (uj_type (uc_common e)) UnicodeAppendCode.impl_Py_TYPE ∗
      fntbl_entry (uf_exact f) (ProtocolCode.impl_Py_IS_TYPE (uj_type (uc_common e))) ∗
      fntbl_entry (uj_feature (uc_common e)) ProtocolCode.impl_PyType_HasFeature ∗
      fntbl_entry (uf_copy f) (clone_body (uc_common e) g))%I.

  Definition uf_types p t base flags uflags :=
    (object_type p t ∗ type_flags t flags ∗ type_flags base uflags)%I.

  Lemma clone_move_frame f p q n c (S R : iProp Σ) :
    S -∗ clone_move f p q n c R -∗ clone_move f p q n c (S ∗ R).
  Proof.
    iIntros "HS (%X & %Y & %src & %dst & %u & %bytes & %old & %Hbounds &
      Hdst & Hsrc & Hkind & Hcopy & HX & HY & Hb & Ho & Hnext)".
    iExists X, Y, src, dst, u, bytes, old. iFrame "Hdst Hsrc Hkind Hcopy HX HY Hb Ho".
    iSplit; first done. iIntros "HX HY Hb Ho". iFrame "HS". by iApply ("Hnext" with "HX HY Hb Ho").
  Qed.

  Lemma clone_work_frame e f p (S : iProp Σ) Φ :
    S -∗ clone_work e f p Φ -∗ clone_work e f p (λ v, S ∗ Φ v)%I.
  Proof.
    iIntros "HS Hwork".
    iDestruct "Hwork" as (P n c A K) "(Hlen & Hlimit & HP & Halloc & Hnext)".
    iExists P, n, c, A, K. iFrame "Hlen Hlimit HP Halloc". iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "HP HA". iFrame "HS". by iApply ("Hfail" with "HP HA").
    - iDestruct "Hnext" as "[_ Hok]". iIntros (q) "HP HK".
      iSpecialize ("Hok" with "HP HK"). by iApply (clone_move_frame with "HS Hok").
  Qed.

  (* The unequal-type comparison needs a live address for both types.
     The source descriptor then supplies the Unicode bit twice. *)
  Lemma wp_from_subtype e f g p (t : loc) flags uflags Φ :
    t.2 ≠ (uf_type f).2 -> feature flags (1 ≪ 28) = true ->
    uf_subtype_entries e f g -∗ uf_types p t (uf_type f) flags uflags -∗
    clone_work (uc_common e) g p Φ -∗
    WP call_ptr (uc_from e) p {{ v, uf_types p t (uf_type f) flags uflags ∗ Φ v }}.
  Proof.
    iIntros (Hne Hflag) "(Hfn & #Htype & His & Hfeature & Hcopy) (Hp & Hflags & Hbase) Hwork".
    set R := (type_flags t flags ∗ type_flags (uf_type f) uflags)%I.
    iAssert (valid_pointer R t) as "#Hlive".
    { iApply (valid_inside _ (type_flags t flags)); last iApply int_field_valid.
      by iIntros "!> [$ _]". }
    iAssert (valid_pointer R (uf_type f)) as "#Hlive_base".
    { iApply (valid_inside _ (type_flags (uf_type f) uflags)); last iApply int_field_valid.
      by iIntros "!> [_ $]". }
    iPoseProof (read_Py_IS_TYPE _ _ p with "Hlive Hlive_base Htype His") as "#Hexact".
    iEval (rewrite /same_type bool_decide_false; last done) in "Hexact".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hget".
    iPoseProof (uj_member_from _ _ _ flags with "Hfeature Hget") as "#Hmember".
    iEval (rewrite Hflag) in "Hmember".
    iApply (wp_PyUnicode_FromObject with "Hfn").
    iExists (object_type p t ∗ R)%I, false. iFrame "Hexact Hp Hflags Hbase".
    iIntros "(Hp & Hflags & Hbase)". iExists (object_type p t ∗ type_flags t flags)%I, true.
    iFrame "Hmember Hp Hflags". iIntros "Hreceiver".
    iPoseProof (uj_reject with "Hmember") as "#Hcheck".
    iApply (wp__PyUnicode_Copy with "Hcopy Hcheck Hreceiver"). iIntros "[Hp Hflags]".
    by iApply (clone_work_frame (uc_common e) g p (uf_types p t (uf_type f) flags uflags) Φ
      with "[$Hp $Hflags $Hbase] Hwork").
  Qed.

  Theorem wp_client_from_subtype client e f g p (t : loc) flags uflags Φ :
    t.2 ≠ (uf_type f).2 -> feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Code.impl_client_from_object (uc_from e)) -∗
    uf_subtype_entries e f g -∗ uf_types p t (uf_type f) flags uflags -∗
    clone_work (uc_common e) g p Φ -∗
    WP call_ptr client p {{ v, uf_types p t (uf_type f) flags uflags ∗ Φ v }}.
  Proof.
    iIntros (Hne Hflag) "Hclient Hcode Htypes Hwork".
    iApply (wp_forward_ptr with "Hclient").
    by iApply (wp_from_subtype _ _ _ _ _ _ _ _ Hne Hflag with "Hcode Htypes Hwork").
  Qed.
End Subtype.
