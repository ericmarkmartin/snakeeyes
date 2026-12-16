From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeRecord UnicodeExtent UnicodeCloneSpan
  UnicodeJoinFrame UnicodeJoinSource UnicodeJoinCopy UnicodeFastCopy UnicodeCopyFrame
  UnicodeCopyBytes UnicodeCopySame UnicodeCopyViews UnicodeCopyRegisters.

Local Open Scope Z_scope.

Definition cc_cursor r c (i : nat) := cc_at (new_start r c) (class_kind c) (Z.of_nat i).

Section At.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* Offset and length are measured in code units. The enclosing
     allocation check bounds both signed byte multiplications. *)
  Lemma wp_uj_copy_span_from u e links r i p x c n k bytes old (P : iProp Σ) R :
    n ≤ allocation_limit c -> Z.of_nat i + Z.of_nat k ≤ n ->
    length bytes = payload_bytes c (Z.of_nat k) -> length old = length bytes ->
    cc_entries (uj_copy u) e links x c -∗
    cc_view e p (class_kind c) (ui_payload p x) P -∗ P -∗
    ui_payload p x ↦{ui_share x} bytes -∗ initialized_record r c n -∗ cc_cursor r c i ↦ old -∗
    (P -∗ ui_payload p x ↦{ui_share x} bytes -∗
      initialized_record r c n -∗ cc_cursor r c i ↦ bytes -∗ R) -∗
    uj_copy_at u r i p k R.
  Proof.
    iIntros (Hlimit Hpart Hbytes Hlen)
      "(Hfn & Hworker & #Hkind & _ & Hto & Hcopy) Hread Hhead Hbytes Hrecord Hold Hnext".
    iIntros (iv nv Hi Hn).
    iApply (wp_fast_same _ e r iv _ p (i2v 0 i64) 0 nv (Z.of_nat k) _ Hi ltac:(done) Hn
      ltac:(lia) with "Hfn Hworker").
    destruct (decide (Z.of_nat k = 0)) as [Hz|Hz].
    - rewrite /payload_bytes Hz Z.mul_0_r in Hbytes.
      have Heq : old = bytes.
      { have Hzero : length old = 0%nat by rewrite Hlen Hbytes.
        apply nil_length_inv in Hzero. apply nil_length_inv in Hbytes. by rewrite Hzero Hbytes. }
      subst old. by iApply ("Hnext" with "Hhead Hbytes Hrecord Hold").
    - have Hpos : 0 ≤ Z.of_nat k by lia.
      have [Hstart _] := payload_range (Z.of_nat i) c ltac:(lia).
      have [Hsize Hcast] := payload_range (Z.of_nat k) c ltac:(lia).
      rewrite Z.mul_comm in Hsize. rewrite Z.mul_comm in Hcast. rewrite Z.mul_comm in Hstart.
      iExists (class_kind c), (new_start r c), (ui_payload p x),
        P, (initialized_record r c n).
      iFrame "Hread Hrecord Hhead".
      iSplitL "Hto"; first by iApply (cc_target with "Hkind Hto").
      iIntros "Hhead Hrecord".
      iExists (ui_share x), bytes, old. iSplit.
      { iPureIntro. rewrite Z.mul_0_r. split; first done. split; first done.
        split; first done. split; first done. split; last done.
        rewrite Hbytes. exact (payload_length c _ Hpos). }
      rewrite /cc_at Z.mul_0_r shift_loc_0. iFrame "Hcopy Hbytes Hold".
      iIntros "Hdest Hbytes". by iApply ("Hnext" with "Hhead Hbytes Hrecord Hdest").
  Qed.

  (* The borrowed source is one instance of the more general view.
     An owning client can supply a view that returns complete cells. *)
  Lemma wp_uj_copy_span u e links r i p x c n k bytes old R :
    ui_shape x -> class_kind c = class_kind (ui_class x) ->
    n ≤ allocation_limit c -> Z.of_nat i + Z.of_nat k ≤ n ->
    length bytes = payload_bytes c (Z.of_nat k) -> length old = length bytes ->
    cc_entries (uj_copy u) e links x c -∗ cc_header p x -∗
    ui_payload p x ↦{ui_share x} bytes -∗ initialized_record r c n -∗ cc_cursor r c i ↦ old -∗
    (cc_header p x -∗ ui_payload p x ↦{ui_share x} bytes -∗
      initialized_record r c n -∗ cc_cursor r c i ↦ bytes -∗ R) -∗
    uj_copy_at u r i p k R.
  Proof.
    iIntros (Hshape Hkind Hlimit Hpart Hbytes Hlen) "#Hentries Hhead Hbytes Hrecord Hold Hnext".
    iPoseProof "Hentries" as "(_ & _ & #Hkind & #Hfrom & _)".
    iPoseProof (cc_source _ _ p _ Hshape with "Hkind Hfrom") as "#Hread".
    iEval (rewrite -Hkind) in "Hread".
    by iApply (wp_uj_copy_span_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlimit Hpart Hbytes Hlen
      with "Hentries Hread Hhead Hbytes Hrecord Hold Hnext").
  Qed.

  Lemma wp_uj_copy_same u e links r i p x c n old R :
    class_kind c = class_kind (ui_class x) ->
    n ≤ allocation_limit c -> Z.of_nat i + ui_length x ≤ n ->
    length old = length (ui_bytes x) ->
    cc_entries (uj_copy u) e links x c -∗ uj_source p x -∗
    initialized_record r c n -∗ cc_cursor r c i ↦ old -∗
    (uj_source p x -∗ initialized_record r c n -∗ cc_cursor r c i ↦ ui_bytes x -∗ R) -∗
    uj_copy_at u r i p (ui_count x) R.
  Proof.
    iIntros (Hkind Hlimit Hpart Hlen) "Hentries (%Hshape & Hlen & Hstate & Hfields & Hbytes)
       Hrecord Hold Hnext".
    have [_ [_ Hbytes]] := Hshape. rewrite /payload_bytes -Hkind in Hbytes.
    iApply (wp_uj_copy_span _ _ _ _ _ _ _ _ _ _ _ _ _ Hshape Hkind Hlimit Hpart Hbytes Hlen
      with "Hentries [$Hstate $Hfields] Hbytes Hrecord Hold").
    iIntros "[Hstate Hfields] Hbytes Hrecord Hdest".
    iApply ("Hnext" with "[$Hlen $Hstate $Hfields $Hbytes] Hrecord Hdest"). done.
  Qed.
End At.
