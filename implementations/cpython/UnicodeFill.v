From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed StringMutation.
From SnakeEyes.CPython Require Import IndexBounds UnicodeClass UnicodeMaximum UnicodeData
  UnicodeReadFrame UnicodeReadBounds UnicodeReadHit UnicodeReadAccess UnicodeModifiable
  UnicodeWrite UnicodeMutable UnicodePrivate.
From SnakeEyes.Examples.StringMutation Require Import Code Prefix Fill.

Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition fill_row p t c flags old ch i :=
    mutable_text p t c flags (fill_prefix old i ch).

  Lemma fill_step_mutable e m links write p cv ch c flags old Φ :
    val_to_Z cv u32 = Some ch -> ch ≤ class_limit c ->
    write_entries e m links write c -∗
    fill_step write p cv (Z.of_nat (length old)) (fill_row p (mo_base m) c flags old ch) Φ.
  Proof.
    iIntros (Hch Hlimit) "#Hentries !>". iIntros (i iv Hi Hv) "Hrow".
    have Hin : in_range i (Z.of_nat (length (fill_prefix old i ch))) = true.
    { rewrite (fill_length old i ch ltac:(lia)) /in_range bool_decide_eq_true. done. }
    iPoseProof (wp_write_mutable _ _ _ _ _ _ _ _ _ _ _ _ Hv Hch Hin Hlimit
      with "Hentries Hrow") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hr Hrow]". iLeft.
    by iEval (rewrite (fill_advance _ _ _ (proj1 Hi))) in "Hrow"; iFrame.
  Qed.

  Definition filled_row p t c flags n ch :=
    (published_header p t flags ∗
      char_row p (CompactData (class_ascii c)) (class_width c) (replicate n ch))%I.

  (* The first read must follow every store. Even on a read miss the
     setter receives the completed object and its original count. *)
  Lemma wp_fill_publish e m read links client get write p nv jv cv index ch c flags old Φ :
    val_to_Z nv i64 = Some (Z.of_nat (length old)) -> val_to_Z jv i64 = Some index ->
    val_to_Z cv u32 = Some ch -> ch ≤ class_limit c ->
    fntbl_entry client (impl_client_fill_read get write) -∗
    write_entries e m links write c -∗ fntbl_entry get (char_read_body read) -∗
    char_checks read -∗ char_entries read links (CompactData (class_ascii c)) -∗
    mutable_text p (mo_base m) c flags old -∗
    char_result read (replicate (length old) ch) index
      (filled_row p (mo_base m) c flags (length old) ch) Φ -∗
    WP fill_read client p nv jv cv {{ Φ }}.
  Proof.
    iIntros (Hn Hj Hch Hlimit) "Hfn Hwrite Hget Hchecks Hentries Hrow Hresult".
    iApply (wp_fill_read _ _ _ _ _ _ _ _ _ _
      (fill_row p (mo_base m) c flags old ch) _ Hn Hj Hch
      with "Hfn [Hwrite] Hrow [Hget Hchecks Hentries Hresult]").
    - by iApply (fill_step_mutable _ _ _ _ _ _ _ _ _ _ _ Hch Hlimit with "Hwrite").
    - rewrite Z.max_r; last lia. iIntros "Hrow".
      iEval (rewrite /fill_row fill_done) in "Hrow".
      iDestruct (publish_mutable with "Hrow") as "[Hheader Hrow]".
      iPoseProof (char_row_access _ _ _ _ _ _ index with "Hentries Hrow") as "Haccess".
      iApply (wp_PyUnicode_ReadChar _ _ _ _ _ _ _ _ _ Hj with "Hget Hchecks Haccess").
      rewrite /char_result. iEval (rewrite /char_result) in "Hresult".
      destruct (at_index (replicate (length old) ch) index).
      + iIntros (v Hv) "Hrow". by iApply ("Hresult" with "[] [$Hheader $Hrow]").
      + iIntros "Hrow". by iApply ("Hresult" with "[$Hheader $Hrow]").
  Qed.

  Theorem wp_fill_mutable e m read links client get write p nv jv cv index ch c flags old :
    val_to_Z nv i64 = Some (Z.of_nat (length old)) -> val_to_Z jv i64 = Some index ->
    val_to_Z cv u32 = Some ch -> ch ≤ class_limit c ->
    0 ≤ index < Z.of_nat (length old) ->
    fntbl_entry client (impl_client_fill_read get write) -∗
    write_entries e m links write c -∗ fntbl_entry get (char_read_body read) -∗
    char_checks read -∗ char_entries read links (CompactData (class_ascii c)) -∗
    mutable_text p (mo_base m) c flags old -∗
    WP fill_read client p nv jv cv {{ v,
      ⌜val_to_Z v u32 = Some ch⌝ ∗ filled_row p (mo_base m) c flags (length old) ch }}.
  Proof.
    iIntros (Hn Hj Hch Hlimit Hindex) "Hfn Hwrite Hget Hchecks Hentries Hrow".
    iApply (wp_fill_publish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hj Hch Hlimit
      with "Hfn Hwrite Hget Hchecks Hentries Hrow").
    rewrite /char_result (fill_lookup _ _ _ Hindex). by iIntros (v Hv) "$".
  Qed.
End Loop.
