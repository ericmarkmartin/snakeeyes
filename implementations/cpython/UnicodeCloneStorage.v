From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields MemCopyModel UnicodeState UnicodeClass
  UnicodeData UnicodeRecord UnicodeAllocator UnicodePayload UnicodeExtent UnicodeJoinProbe
  UnicodeJoinSource UnicodeCloneMove.
Require SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (T R : iProp Σ).

  Definition clone_access f links x :=
    (data_entries (clone_data f) links (ui_path x) ∗
      fntbl_entry (clone_kind f) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      fntbl_entry (clone_memcpy f) memcpy_body)%I.

  Lemma clone_into f links p q x dst old T R :
    ui_length x ≤ allocation_limit (ui_class x) -> length old = length (ui_bytes x) ->
    clone_access f links x -∗ reads_ptr T (call_ptr (clone_data f) q) dst -∗
    uj_source p x -∗ T -∗ dst ↦ old -∗
    (uj_source p x -∗ T -∗ dst ↦ ui_bytes x -∗ R) -∗
    clone_move f p q (ui_length x) (ui_class x) R.
  Proof.
    iIntros (Hfit Hlen) "(Hdata & Hkind & Hcopy) Hread
      (%Hshape & Hlen & Hstate & Hfields & Hbytes) HT Hold Hnext".
    have [_ [Hk Hb]] := Hshape.
    iExists (state_byte p (ui_bits x) ∗ data_fields p (ui_bits x) (ui_path x))%I,
      T, (ui_payload p x), dst, (ui_share x), (ui_bytes x), old.
    iSplit; first by iPureIntro; split; [split; [rewrite /ui_length; lia|done]|done].
    iFrame "Hread Hcopy Hstate Hfields HT Hbytes Hold".
    iSplitL "Hdata"; first by iApply (uj_data with "Hdata").
    iSplitL "Hkind".
    - iApply (uj_access _ (state_byte p (ui_bits x)) with "[] [Hkind]").
      + iIntros "!> [Hstate Hfields]". iFrame "Hstate". iIntros "Hstate". by iFrame.
      + by iApply (uj_width _ _ _ _ Hk with "Hkind").
    - iIntros "[Hstate Hfields] HT Hbytes Hdst".
      iApply ("Hnext" with "[Hlen Hstate Hfields Hbytes] HT Hdst"). by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition clone_output e q x :=
    unicode_record token e q (ui_class x) (ui_length x) (ui_bytes x).

  Lemma clone_created f links e p q x R :
    ui_length x ≤ allocation_limit (ui_class x) ->
    clone_access f links x -∗
    data_entries (clone_data f) links (CompactData (class_ascii (ui_class x))) -∗
    uj_source p x -∗ new_owner token e q (ui_class x) (ui_length x) -∗
    (uj_source p x -∗ clone_output e q x -∗ R) -∗
    clone_move f p q (ui_length x) (ui_class x) R.
  Proof.
    iIntros (Hfit) "Haccess Hdata Hsrc Howner Hnext".
    iDestruct (unicode_owner_contents with "Howner") as (old) "(Hticket & Hrecord & %Hold & Hraw)".
    iAssert (⌜length (ui_bytes x) = payload_bytes (ui_class x) (ui_length x)⌝)%I as %Hlen.
    { iDestruct "Hsrc" as "[%Hshape _]". by destruct Hshape as [_ [_ ?]]. }
    iPoseProof (read_initialized_data _ _ q _ (ui_length x) with "Hdata") as "#Hread".
    iApply (clone_into f links p q x _ old _ _ Hfit ltac:(congruence)
      with "Haccess Hread Hsrc Hrecord Hraw").
    iIntros "Hsrc Hrecord Hdone". iApply ("Hnext" with "Hsrc [Hticket Hrecord Hdone]"). by iFrame.
  Qed.
End Storage.
