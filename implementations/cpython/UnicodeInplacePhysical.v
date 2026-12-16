From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.CPython Require Import MemoryGC CharKind UnicodeFlags UnicodeUnit UCS4Span
  UnicodeMoveFrame UnicodeInplaceFrame UnicodeInplaceMath UnicodeInplaceStart UnicodeInplace
  UnicodeInplaceFields UnicodeInplaceProbe UnicodeInplaceFlush UnicodeInplaceChecks
  UnicodeInplacePublish UnicodeInplaceMemory.

Local Open Scope Z_scope.

Definition uin_layout bits width old (before : val) :=
  flag_bit bits 5 = 0 ∧ kind_bits bits = unit_kind width ∧
  0 ≤ old ∧ Z.of_nat (length before) = uin_sizeof width old.

Lemma uin_buffer_nonempty bits width old before :
  uin_layout bits width old before -> length before ≠ 0%nat.
Proof.
  intros (_ & _ & Hn & Hsize). rewrite /uin_sizeof in Hsize.
  have := unit_positive width. nia.
Qed.

Section Physical.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uin_services e links d cache :=
    (uin_probes e links d ∗ uin_flush_entries token e cache ∗ uin_writes e cache ∗
      realloc_api (aligned_ticket token) ObjectDomain (um_realloc e))%I.

  Definition uin_outcome e p bits width old n d before cache Φ :=
    (if decide (n > uin_limit width) then
       uin_header token p bits old d before cache -∗ uin_failure e Φ
     else uin_reply token e p bits width old n d before cache Φ)%I.

  Lemma uin_physical e links p bits width old n d before cache Φ :
    0 < n -> uin_layout bits width old before ->
    uin_services e links d cache -∗ uin_header token p bits old d before cache -∗
    uin_outcome e p bits width old n d before cache Φ -∗ uin_resize e p n Φ.
  Proof.
    iIntros (Hn Hlayout) "(Hprobes & Hfree & (Hset & #Hkind & Hwrite) & Halloc) Hheader Hnext".
    have Hraw := uin_buffer_nonempty _ _ _ _ Hlayout.
    destruct Hlayout as (Hcompact & Hkind & _).
    iApply (uin_checks _ _ _ _ _ _ _ _ _ _ _ _ Hcompact Hkind Hraw with
      "Hkind Hprobes Hfree Hheader").
    rewrite /uin_outcome. destruct (decide (n > uin_limit width)); first done.
    iIntros "Hheader". by iApply (uin_request_memory _ _ _ _ _ _ _ _ _ _ _ Hn Hkind with
      "Halloc [$Hset $Hkind $Hwrite] Hheader Hnext").
  Qed.

  Theorem wp_resize_buffer api e links p v bits width old n d before cache Φ :
    val_to_Z v i64 = Some n -> 0 < n -> uin_layout bits width old before ->
    fntbl_entry api (uin_body e) -∗ uin_services e links d cache -∗
    uin_header token p bits old d before cache -∗
    uin_outcome e p bits width old n d before cache Φ -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hlayout) "Hfn Hsvc Hheader Hnext".
    iApply (wp_resize_inplace _ _ _ _ _ _ Hv Hn with "Hfn").
    by iApply (uin_physical _ _ _ _ _ _ _ _ _ _ _ Hn Hlayout with "Hsvc Hheader Hnext").
  Qed.
End Physical.
