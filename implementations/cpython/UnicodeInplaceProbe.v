From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import MemoryGC Fields Probe CharKind UnicodeData UnicodeFlags UnicodeState
  UnicodeJoinProbe UTF8ViewFields UTF8ViewFlags UnicodeMoveFrame UnicodeCacheCompare
  UnicodeCacheCheck UnicodeCacheEmpty UnicodeInplaceFields UnicodeInplaceRead UnicodeInplaceLive.
Require SnakeEyes.CPython.UnicodeMoveCode SnakeEyes.CPython.UTF8ViewCode
  SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope Z_scope.

Section Probe.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (P : iProp Σ).

  Definition uin_probes e links d :=
    (data_entries (um_data e) links (IndirectData d) ∗ um_cache_entries e ∗
     fntbl_entry (um_share e)
       (UnicodeMoveCode.impl__PyUnicode_SHARE_UTF8 (um_data e) (um_cache e)))%I.

  Lemma uin_kind api p bits P :
    state_access p bits P -∗
    fntbl_entry api UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    uj_value P (call_ptr api p) i32 (kind_bits bits).
  Proof.
    iIntros "#Hstate #Hfn !>". iIntros (Φ) "HP Hnext".
    iPoseProof (wp_kind_state_from with "Hstate Hfn HP") as "Hread".
    iApply (wp_wand with "Hread"). iIntros (v) "[Hv HP]".
    by iApply ("Hnext" with "Hv HP").
  Qed.

  Lemma uin_storage_state p bits n d raw cache state ticket :
    state_access p bits state -∗
    state_access p bits (uin_storage token p n d raw cache state ticket).
  Proof.
    iIntros "#Haccess !> [Hstate Hrest]".
    iDestruct ("Haccess" with "Hstate") as "(%q & %v & %Hv & Hcell & Hrestore)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hcell".
    iDestruct ("Hrestore" with "Hcell") as "Hstate". by iFrame.
  Qed.

  Lemma uin_view_state p bits n d raw cache state ticket :
    state_access p bits state -∗
    state_access p bits (uin_view token p n d raw cache state ticket).
  Proof.
    iIntros "#Haccess !> [Hslot Hfields]".
    iDestruct (uin_storage_state with "Haccess Hfields") as "(%q & %v & %Hv & Hcell & Hrestore)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hcell".
    iDestruct ("Hrestore" with "Hcell") as "Hfields". by iFrame.
  Qed.

  Lemma uin_cache_read_from api p n d raw cache state ticket :
    fntbl_entry api UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    reads_ptr (uin_view token p n d raw cache state ticket) (call_ptr api p) (uin_cache_ptr d cache).
  Proof.
    iIntros "#Hfn !>". iIntros (Φ) "(Hslot & Hstate & (#Hb & Hlen & Hptr) & Hrest) Hnext".
    iPoseProof (wp__PyUnicode_UTF8 with "Hfn Hb Hptr") as "Hread".
    iApply (wp_wand with "Hread"). iIntros (v) "[-> Hptr]".
    iApply "Hnext". rewrite /uin_view /uin_storage /view_cache. by iFrame "Hb ∗".
  Qed.

  Lemma uin_inline_from e p bits n d raw cache state ticket :
    flag_bit bits 5 = 0 -> state_access p bits state -∗ view_flag_entries (um_flags e) -∗
    reads_flag (uin_view token p n d raw cache state ticket) (call_ptr (um_inline e) p) false.
  Proof.
    intros Hbit.
    have Hinline : utf8_inline bits = false.
    { rewrite /utf8_inline. apply bool_decide_eq_false_2. lia. }
    rewrite -Hinline. iIntros "Haccess Hfn".
    iApply (um_inline_from with "Hfn [Haccess]"). by iApply uin_view_state.
  Qed.

  Lemma uin_state p bits n d raw cache :
    ⊢ state_access p bits (uin_fields token p bits n d raw cache).
  Proof.
    iApply (uin_storage_state p bits n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw)) with "[]").
    iApply state_access_byte.
  Qed.

  Lemma uin_cache_read api p bits n d raw cache :
    fntbl_entry api UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    reads_ptr (uin_row token p bits n d raw cache) (call_ptr api p) (uin_cache_ptr d cache).
  Proof.
    apply (uin_cache_read_from api p n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw))).
  Qed.

  Lemma uin_inline e p bits n d raw cache :
    flag_bit bits 5 = 0 -> view_flag_entries (um_flags e) -∗
    reads_flag (uin_row token p bits n d raw cache) (call_ptr (um_inline e) p) false.
  Proof.
    iIntros (Hbit) "Hfn".
    iApply (uin_inline_from e p bits n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw)) Hbit with "[] Hfn").
    iApply state_access_byte.
  Qed.
End Probe.
