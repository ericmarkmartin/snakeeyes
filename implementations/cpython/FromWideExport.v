From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck FeatureSizes
  Increment CountWord IntegerCell BufferStorage UnicodeClass UnicodeUnit UnicodeData
  UnicodeRecord UnicodeExtent UnicodeNewFrame UnicodeAllocatedRows UCS4Header UCS4Input
  WideCharCode WideCharFrame WideCharCheck WideCharStorage WideCharWorker WideCharRow WideCharKnown
  FromWideEntry FromWideClass FromWideFill FromWideStorage FromWideNew.

Local Open Scope Z_scope.

Lemma fw_terminated_count s :
  fw_regular s -> character_count s ≤ allocation_limit (fw_class s) ->
  character_count s < max_int i64.
Proof.
  intros Hreg Hbound. have [Hn _] := allocation_fits _ _ (fw_positive _ Hreg) Hbound.
  destruct Hn. lia.
Qed.

Section Export.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition fw_receipt new p s :=
    (⌜has_layout_loc p void*⌝ ∗ object_type p (nu_type new) ∗ low_count p 1 ∗ upper_half p ∗
      integer_field (p +ₗ 24) i64 (-1) ∗
      (if class_ascii (fw_class s) then emp else clear_cache p) ∗
      token ObjectDomain p (record_bytes (fw_class s) (character_count s)) ∗
      byte_block (p +ₗ 33) 7)%I.

  Lemma fw_terminated p s :
    valid_text s -> has_layout_loc p void* ->
    data_pointer p (fw_path s) ↦ native_units (fw_width s) s -∗
    canonical_zero (new_end p (fw_class s) (character_count s)) (fw_width s) -∗
    wchar_input (data_pointer p (fw_path s)) (fw_width s) s.
  Proof.
    iIntros (Hvalid Hp) "Hdata [_ Hzero]". iSplit.
    - iPureIntro. split.
      + have Ha := new_end_aligned p (fw_class s) 0 Hp.
        by rewrite /new_end /unit_address offset_loc_0 in Ha.
      + apply List.Forall_forall. intros c Hin.
        have Hfit := fw_fits _ Hvalid. apply List.Forall_forall with (x := c) in Hfit; first by destruct Hfit.
        done.
    - iExists 1%Qp. rewrite /terminated native_split.
      have Hzero : native_units (fw_width s) [0] = i2v 0 (unit_type (fw_width s)) by apply app_nil_r.
      rewrite Hzero. by iFrame.
  Qed.

  (* Recombine the written payload with the actual terminator from
     PyUnicode_New. No separately supplied text or zero row is needed. *)
  Lemma fw_export_row t links new p s :
    fw_regular s -> valid_text s ->
    fntbl_entry (wc_length t) impl_unicode_get_widechar_size -∗
    wc_entries t links (fw_path s) (fw_width s) -∗
    new_receipt token new p (fw_class s) (character_count s) -∗ fw_row s p -∗
    fw_receipt new p s ∗ wchar_object t links p (fw_path s) (fw_width s) s.
  Proof.
    iIntros (Hreg Hvalid) "#Hlen Hentries
      (%Hp & Ht & Hlow & Hhi & Hhash & [Hzero Hcache] & Hticket & Hpad)
      (%Hlimit & (%ty & %flags & %Hbit & Htag & Hflags) & [Hloc Hn] & Hdata)".
    iAssert (⌜p.2 ≠ 0⌝)%I as %Hnz.
    { iDestruct "Hlow" as "[#Hb _]". iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
      change (1 ≤ p.2) in Hmin. iPureIntro. lia. }
    iSplitL "Ht Hlow Hhi Hhash Hcache Hticket Hpad"; first by iFrame.
    iSplitL "Htag Hflags"; first by iExists ty, flags; iFrame.
    iDestruct (fw_terminated p s Hvalid Hp with "Hdata Hzero") as "Hinput".
    iSplit; first by iPureIntro; split; first apply fw_terminated_count.
    iFrame "Hlen Hloc Hn Hinput". rewrite /wc_entries /fw_path /WideCharWorker.wc_library.
    by destruct (fw_width s), (class_ascii (fw_class s)); iDestruct "Hentries" as "#Hentries"; iModIntro.
  Qed.
End Export.
