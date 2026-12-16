From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCReference UnicodeClass
  UnicodeNewFrame UnicodeModifiable UnicodeResizeGuard UnicodeResizeMove UnicodeMoveFrame
  UnicodeMoveGuard UnicodeMovePrivate UnicodeMoveWorker UnicodeWarmFields UnicodeWarmFlush
  UnicodeWarmMove UnicodeWarmLoan.
Require SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Worker.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uw_slot e pv p new c s k bytes (n : nat) Φ :=
    (if bool_decide (Z.of_nat n > allocation_limit c) then
       tracer_disabled (um_runtime e) -∗ pointer_word pv p -∗ uw_text token new p c s k bytes -∗
         um_nomemory e (Φ (i2v (-1) i32))
     else um_slot token e pv p new c s n Φ)%I.

  Lemma uw_assign e pv p new c s k bytes n Φ :
    pointer_word pv p -∗ uw_slot e pv p new c s k bytes n Φ -∗
    uw_outcome token e p new c s k bytes n (ur_reallocated pv Φ).
  Proof.
    rewrite /uw_slot /uw_outcome. case_bool_decide; last by iApply um_assign.
    iIntros "Hslot Hnext Htrace Hobject".
    iApply (wp_wand with "(Hnext Htrace Hslot Hobject)"). iIntros (v) "Hout".
    iLeft. iFrame. by iPureIntro; apply val_to_of_loc.
  Qed.

  Theorem wp_unicode_resize_warm e helper links m pv p new c s k bytes n flags v Φ :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    character_count s ≠ Z.of_nat n -> nu_type new = mo_base m ->
    um_worker_entries e m -∗ um_services token e helper links c -∗ uw_flush token e -∗
    tracer_disabled (um_runtime e) -∗ pointer_word pv p -∗
    uw_text token new p c s k bytes -∗ type_flags (nu_type new) flags -∗
    (type_flags (nu_type new) flags -∗ uw_slot e pv p new c s k bytes n Φ) -∗
    WP call_index (ur_worker (um_resize e)) pv v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hdiff Htype)
      "(Hworker & Hlen & Hmodify & Hcompact) Hservices Hfree Htrace Hslot Hobject Hflags Hnext".
    iAssert (fntbl_entry (ur_is_compact (um_resize e)) UnicodeDataCode.impl_snakeeyes_unicode_compact)
      as "#Hcompact_flag".
    { iDestruct "Hservices" as "(_ & _ & [(_ & _ & $) _] & _)". }
    iApply (wp_unicode_resize_mutable _ _ _ _ _ _ (uw_text token new p c s k bytes)
      (type_flags (nu_type new) flags) _ Hv Hn Hdiff with
      "Hworker Hcompact [Hlen] [Hmodify] [] Hslot Hobject Hflags").
    - by iApply uw_read_length.
    - by iApply (uw_read_private _ _ _ _ _ _ _ _ _ _ Htype with "Hmodify").
    - by iApply uw_read_compact.
    - iIntros "Hslot Hobject Hflags".
      iApply (uw_move with "Hservices Hfree Htrace Hobject").
      by iApply (uw_assign with "Hslot (Hnext Hflags)").
  Qed.
End Worker.
