From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Fields UnicodeClass UnicodeState UnicodeFlags UnicodeData
  UnicodeJoinProbe UnicodeJoinSource UnicodeJoinText UnicodeCopyViews
  UnicodeSliceFrame UnicodeSliceInput UnicodeSliceRoute UnicodeSliceSpan.
Require SnakeEyes.CPython.UnicodeCharCode SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Source.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ul_entries e links x :=
    (fntbl_entry (ul_ascii e) UnicodeDataCode.impl_snakeeyes_unicode_ascii ∗
      fntbl_entry (ul_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      data_entries (ul_data e) links (ui_path x))%I.

  Definition ul_consume e c d s Φ :=
    if class_ascii c then
      (∀ v, ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
        WP call_index (ul_from_ascii e) d v {{ Φ }})%I
    else
      (∀ k v, ⌜val_to_Z k i32 = Some (class_kind c)⌝ -∗
        ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
        WP ul_kind_call (ul_from_kind e) k d v {{ Φ }})%I.

  Lemma ul_flags e p x :
    ui_shape x ->
    fntbl_entry (ul_ascii e) UnicodeDataCode.impl_snakeeyes_unicode_ascii -∗
    uj_value (cc_header p x) (call_ptr (ul_ascii e) p) u32
      (bool_to_Z (class_ascii (ui_class x))).
  Proof.
    iIntros ([Ha _]). iIntros "#Hfn !>" (Φ) "[Hstate Hfields] Hnext".
    iPoseProof (wp_snakeeyes_unicode_ascii with "Hfn Hstate") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hstate]". rewrite Ha in Hv.
    by iApply ("Hnext" with "[] [$Hstate $Hfields]").
  Qed.

  (* Discharge the physical tests before opening a read-only loan
     covering precisely the source span consumed by the constructor. *)
  Lemma ul_load e links p x s i j Φ :
    uj_text x s -> ul_sized (ui_class x) s ->
    0 ≤ i < character_count s -> i ≤ Z.min j (character_count s) ->
    ul_entries e links x -∗ uj_source p x -∗
    (ul_window p x s i j -∗
      ul_consume e (ui_class x) (ul_start p x i) (ul_slice s i j) Φ) -∗
    ul_input e p i (ul_count s i j) Φ.
  Proof.
    iIntros (Htext Hsize Hi Hj)
      "(Hascii & Hkind & Hdata) (%Hshape & Hlen & Hstate & Hfields & Hraw) Hnext".
    iExists (cc_header p x), (class_ascii (ui_class x)), (class_kind (ui_class x)), (ui_payload p x).
    iSplitL "Hascii"; first by iApply (ul_flags _ _ _ Hshape with "Hascii").
    iSplitL "Hkind".
    { destruct (class_ascii (ui_class x)); first done.
      iApply (uj_access _ (state_byte p (ui_bits x)) with "[] [Hkind]").
      - iIntros "!> [Hstate Hfields]". iFrame "Hstate". iIntros "Hstate". by iFrame.
      - by iApply (uj_width _ _ _ _ (proj1 (proj2 Hshape)) with "Hkind"). }
    iSplitL "Hdata"; first by iApply (uj_data with "Hdata").
    iFrame "Hstate Hfields". iIntros "[Hstate Hfields]".
    iDestruct (ul_window_open p x s i j Htext Hi with "[$Hlen $Hstate $Hfields $Hraw]")
      as "Hwindow"; first done.
    iAssert (loc_in_bounds (ul_start p x i) 0) as "#Hb".
    { iDestruct "Hwindow" as "[Hbytes _]". by iApply heap_mapsto_loc_in_bounds_0. }
    iSpecialize ("Hnext" with "Hwindow").
    iEval (rewrite /ul_consume (ul_inside_length _ _ _ Hi Hj)) in "Hnext".
    destruct (class_ascii (ui_class x)) eqn:Ha.
    - have Hwidth : class_kind (ui_class x) = 1 by destruct (ui_class x).
      rewrite /ul_ascii_span. iEval (rewrite /ul_start Hwidth Z.mul_1_l) in "Hb".
      iEval (rewrite /ul_start Hwidth Z.mul_1_l) in "Hnext". by iFrame "Hb Hnext".
    - iFrame "Hb Hnext". iPureIntro. by apply (ul_offset_fits _ _ _ Hsize).
  Qed.
End Source.
