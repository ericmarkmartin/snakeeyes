From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CPython Require Import SequenceCheck FeatureSizes UnicodeClass UnicodeData
  UnicodeAllocation UnicodeRecord UnicodeMemory UnicodeNewFrame UnicodeNewRequest UnicodeNew
  UnicodeAllocator UnicodeAllocatedRows UnicodeNewStorage UnicodeRows UCS4Header
  FromWideWord FromWideScanFrame FromWideEntry FromWideClass FromWideRoom FromWideFill
  FromWideStorage.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition fw_row s p :=
    (⌜character_count s ≤ allocation_limit (fw_class s)⌝ ∗
      has_feature p 28 ∗ fw_payload p (fw_path s) s)%I.

  Lemma new_owner_fw new p s flags :
    feature flags (1 ≪ 28) = true ->
    character_count s ≤ allocation_limit (fw_class s) ->
    type_flags (nu_type new) flags -∗
    new_owner token new p (fw_class s) (character_count s) -∗
    type_flags (nu_type new) flags ∗
    new_receipt token new p (fw_class s) (character_count s) ∗
    fw_storage s (fw_row s) p.
  Proof.
    iIntros (Hflags Hlimit) "Hflags Howner".
    iDestruct (new_owner_row _ _ _ _ _ _ Hflags with "Hflags Howner")
      as "($ & Hreceipt & [Hfeature Hlen] & Hheader & Hpayload)".
    iAssert (⌜has_layout_loc p void*⌝)%I as %Hp.
    { by iDestruct "Hreceipt" as "[$ _]". }
    iFrame "Hreceipt". iSplitL "Hlen Hheader Hpayload"; last by iIntros "Hpayload"; iFrame.
    iDestruct (new_payload_room _ _ _ Hp with "Hpayload") as "Hroom".
    iAssert (loc_in_bounds (new_start p (fw_class s)) 0) as "#Hb".
    { iDestruct "Hroom" as "(_ & %v & _ & Hv)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hv"). }
    iSplit; first done. iFrame "Hroom Hlen".
    by iApply (compact_location with "Hheader Hb").
  Qed.

  (* Failure retains the old type count. Success carries the actual
     allocation ticket, the object count of one, and the incremented
     type count all the way across payload initialization. *)
  Definition fw_live_row new refs flags S s p :=
    (new_live token new refs flags S (fw_class s) (character_count s) p ∗ fw_row s p)%I.

  Theorem fw_new_supply e new h N rt tbl s refs flags R S :
    fw_regular s -> valid_text s -> feature flags (1 ≪ 28) = true ->
    new_services token new h (fw_new e) N rt tbl -∗ new_state new refs flags -∗
    new_paths new h R S -∗
    fw_supply e s (R ∗ new_state new refs flags) (fw_live_row new refs flags S s).
  Proof.
    iIntros (Hreg Hvalid Hflags) "Hservices Hstate Hpaths". iIntros (v u Hv Hu).
    have Hn := fw_positive _ Hreg. have [[_ Hm] _] := wide_peak_bound _ Hvalid.
    destruct (decide (character_count s > allocation_limit (fw_class s))) as [Hover|Hlimit].
    - iDestruct "Hservices" as "((Hfn & _) & _)". iDestruct "Hpaths" as "[Hoom _]".
      iApply (wp_PyUnicode_New _ _ _ _ _ _ _ Hv Hu with "Hfn").
      rewrite /new_route /new_request decide_False; last lia.
      rewrite decide_False; last lia. rewrite /new_attempt decide_False; last lia.
      rewrite decide_True; last done. iApply (wp_wand with "Hoom"). iIntros (out) "[Hnull HR]".
      iLeft. by iFrame.
    - iPoseProof (wp_new_storage token new h (fw_new e) N rt tbl v u _ _ refs flags R S
        (fw_storage s (fw_row s)) Hv Hu Hn Hm with "Hservices Hstate Hpaths []") as "Hrun".
      { iIntros (p) "Hflags Howner". iApply (new_owner_fw _ _ _ _ Hflags with "Hflags Howner"). lia. }
      iApply (wp_wand with "Hrun"). iIntros (v') "[Hfail|Hok]"; first by iLeft.
      iRight. iDestruct "Hok" as (p Hp) "(Htest & [Hready Hclose] & Hlive)".
      iExists p. iFrame "Htest Hready". iSplit; first done. iIntros "Hpayload".
      iFrame "Hlive". by iApply "Hclose".
  Qed.
End Storage.
