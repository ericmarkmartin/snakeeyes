From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Probe Payload ReserveCells SequenceCheck GCReference
  UnicodeRecord UnicodeNewFrame UnicodeJoinText UnicodeJoinFrame UnicodeModifiable
  UnicodeAppendStore UnicodeResizeGuard UnicodeResizePrefix UnicodeResizeMove UnicodeResizeWorker
  UnicodeJoinProbe UnicodeMove UnicodeMoveFrame UnicodeMoveGuard UnicodeMovePrivate UnicodeMoveLoan.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Worker.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition um_slot e pv p new c s n Φ :=
    ((tracer_disabled (um_runtime e) -∗ pointer_word pv p -∗ uj_plain token new p c s -∗
       um_nomemory e (Φ (i2v (-1) i32))) ∧
     (∀ r, ⌜r ≠ NULL_loc⌝ -∗ tracer_disabled (um_runtime e) -∗ pointer_word pv r -∗
       ur_prefix token new r c n (take n s) -∗ Φ (i2v 0 i32)))%I.

  (* A successful move does not decrement the old address. On
     failure the outer slot is unchanged when reporting the error. *)
  Lemma um_assign e pv p new c s n Φ :
    pointer_word pv p -∗ um_slot e pv p new c s n Φ -∗
    um_outcome token e p new c s n (ur_reallocated pv Φ).
  Proof.
    iIntros "Hslot Hnext". iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Htrace Hobject".
      iApply (wp_wand with "(Hfail Htrace Hslot Hobject)"). iIntros (v) "Hout".
      iLeft. iFrame. by iPureIntro; apply val_to_of_loc.
    - iDestruct "Hnext" as "[_ Hnext]". iIntros (r Hnz) "Htrace Hprefix".
      iRight. iExists r. iSplit; first done.
      iAssert (loc_in_bounds r 0) with "[Hprefix]" as "#Hb".
      { iDestruct "Hprefix" as "(_ & _ & [#Hb _] & _)".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iSplitR; first by iApply wp_if_precond_alloc.
      iApply (ua_place_from with "Hslot"). iIntros "Hslot".
      by iApply ("Hnext" with "[] Htrace Hslot Hprefix").
  Qed.

  Definition um_worker_entries e m :=
    (fntbl_entry (ur_worker (um_resize e)) (ur_worker_body (um_resize e)) ∗
      fntbl_entry (uj_length (ur_common (um_resize e))) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
      modify_entries m (ur_modifiable (um_resize e)) ∗
      fntbl_entry (ur_compact (um_resize e)) (um_body e))%I.

  (* The two modifiability checks read the same input. Preserve
     any cache state until the branch that first invalidates it. *)
  Lemma wp_unicode_resize_mutable e pv p v old n (P R : iProp Σ) Φ :
    val_to_Z v i64 = Some n -> 0 < n -> old ≠ n ->
    fntbl_entry (ur_worker (um_resize e)) (ur_worker_body (um_resize e)) -∗
    fntbl_entry (ur_compact (um_resize e)) (um_body e) -∗
    reads_size P (call_ptr (uj_length (ur_common (um_resize e))) p) old -∗
    reads_flag (P ∗ R) (call_ptr (ur_modifiable (um_resize e)) p) true -∗
    uj_value P (call_ptr (ur_is_compact (um_resize e)) p) u32 1 -∗
    pointer_word pv p -∗ P -∗ R -∗
    (pointer_word pv p -∗ P -∗ R -∗ um_mutate e p n (ur_reallocated pv Φ)) -∗
    WP call_index (ur_worker (um_resize e)) pv v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hdiff) "Hworker Hcompact Hlength #Hmodify Hflag Hslot HP HR Hnext".
    iApply (wp_unicode_resize _ _ _ _ _ _ Hv with "Hworker").
    iExists p, old, P. iFrame "Hslot HP Hlength".
    iIntros "Hslot HP". rewrite bool_decide_eq_false_2; last done.
    rewrite /ur_changed bool_decide_eq_false_2; last lia.
    iExists (P ∗ R)%I, true. iFrame "Hmodify HP HR".
    iIntros "[HP HR]". iExists P, true. iFrame "HP Hflag".
    iIntros "HP" (z Hz).
    iApply (wp_resize_compact_mutable _ _ _ _ _ (P ∗ R)%I _ Hz Hn with
      "Hcompact Hmodify [$HP $HR]").
    iIntros "[HP HR]". by iApply ("Hnext" with "Hslot HP HR").
  Qed.

  (* One mutable block supplies the length, compactness and both
     modifiability tests. No copy or release service is used. *)
  Theorem wp_unicode_resize_private e helper links m pv p new c s n flags v Φ :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    character_count s ≠ Z.of_nat n -> nu_type new = mo_base m ->
    um_worker_entries e m -∗ um_services token e helper links c -∗
    tracer_disabled (um_runtime e) -∗ pointer_word pv p -∗
    uj_plain token new p c s -∗ type_flags (nu_type new) flags -∗
    (type_flags (nu_type new) flags -∗ um_slot e pv p new c s n Φ) -∗
    WP call_index (ur_worker (um_resize e)) pv v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hdiff Htype)
      "(Hworker & Hlen & #Hmodify & Hcompact) Hservices Htrace Hslot Hobject Hflags Hnext".
    iAssert (fntbl_entry (ur_is_compact (um_resize e)) UnicodeDataCode.impl_snakeeyes_unicode_compact)
      as "#Hcompact_flag".
    { iDestruct "Hservices" as "(_ & _ & [(_ & _ & $) _] & _)". }
    iApply (wp_unicode_resize_mutable _ _ _ _ _ _ (uj_plain token new p c s)
      (type_flags (nu_type new) flags) _ Hv Hn Hdiff with
      "Hworker Hcompact [Hlen] [] [] Hslot Hobject Hflags").
    - by iApply um_read_length.
    - by iApply (read_um_private _ _ _ _ _ _ _ _ Htype with "Hmodify").
    - by iApply um_read_compact.
    - iIntros "Hslot Hobject Hflags".
      iApply (um_private_move with "Hservices Htrace Hobject").
      by iApply (um_assign with "Hslot (Hnext Hflags)").
  Qed.
End Worker.
