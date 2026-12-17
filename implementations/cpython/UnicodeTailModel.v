From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck TruthDispatch UnicodeData UnicodeTypeLoan
  UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan UnicodeSliceSpan UnicodeTailRoute
  UnicodeTailPoints UnicodeTailFrame UnicodeTailRows UnicodeTailStorage UnicodeTailSources
  UnicodeTailApi UnicodeTailClients MemCompareModel MemCompareEntry.
Require SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Lemma ut_whole s dir :
  search (Tail dir) s s 0 (character_count s) = 1.
Proof.
  have Hn : 0 ≤ character_count s by rewrite /character_count; lia.
  have Hlimit : ut_limit s s (character_count s) = 0.
  { rewrite /ut_limit /ut_stop /ut_start /adjust_bound.
    have -> : (character_count s <? 0) = false by apply Z.ltb_ge.
    rewrite Z.min_id. lia. }
  have Hwin : ut_window s s 0 by rewrite /ut_window; lia.
  rewrite ut_search Hlimit. change (ut_start s 0) with 0.
  rewrite bool_decide_false; last lia.
  have -> : ut_offset dir 0 0 = 0 by rewrite /ut_offset; case_bool_decide.
  rewrite /ut_test ut_slice_window // drop_0 take_ge; last done.
  rewrite /same_text. by destruct list_eq_dec.
Qed.

Section Model.
  Context `{!refinedcG Σ}.

  (* No disjointness assumption: prefix and suffix can both compare
     a single string with itself, even through the library call. *)
  Theorem wp_client_tailmatch_self client api worker e checks links p x s t flags nv dv dir :
    val_to_Z nv i64 = Some (character_count s) -> val_to_Z dv i32 = Some dir ->
    uj_text x s -> ul_sized (ui_class x) s ->
    ul_aligned (ui_payload p x) (ui_class x) -> feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Code.impl_client_tailmatch api) -∗ ut_program api worker e checks -∗
    ut_entries e links x -∗ fntbl_entry (ut_compare e) memcmp_body -∗
    object_type p t -∗ type_flags t flags -∗ uj_source p x -∗
    WP search_expr client (p,p,i2v 0 i64,nv,dv) {{ v, ⌜val_to_Z v i64 = Some 1⌝ ∗
       object_type p t ∗ type_flags t flags ∗ uj_source p x }}.
  Proof.
    iIntros (Hn Hd Hs Hsize Haligned Hflag) "Hclient Hapi Hentries Hlib Hp Hflags Hsource".
    iAssert (ut_entries e links x ∗ ut_entries e links x)%I with "[Hentries]" as "[Hl Hr]".
    { rewrite /ut_entries /data_entries. destruct (ui_path x);
        iDestruct "Hentries" as "#Hentries"; by iSplit. }
    iPoseProof (wp_memcmp with "Hlib") as "#Hcompare".
    iPoseProof (wp_client_tailmatch_storage client api worker e checks links p p
      (i2v 0 i64) nv dv 0 (character_count s) dir s s
      (object_type p t ∗ type_flags t flags)%I (uj_source p x) ltac:(done) Hn Hd
      with "Hclient Hapi Hcompare [Hl Hr] [$Hp $Hflags] Hsource") as "Hrun".
    { iExists x, x. iSplit; first done.
      iSplitL "Hl"; last iSplitL "Hr"; last iApply ut_alias.
      all: iSplit; first done.
      all: iSplit; first by iApply unicode_type_fields.
      all: done. }
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & [$ $] & $)".
    by rewrite ut_whole in Hv.
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Corollary wp_client_tailmatch_modeled client api worker e checks links :
    fntbl_entry client (Code.impl_client_tailmatch api) -∗
    ut_program api worker e checks -∗ fntbl_entry (ut_compare e) memcmp_body -∗
    ut_inputs model runtime receiver e links -∗
    search_spec model runtime receiver MatchEnd client.
  Proof.
    iIntros "Hclient Hapi Hlib Hinputs".
    iApply (wp_client_tailmatch with "Hclient Hapi [Hlib] Hinputs").
    by iApply wp_memcmp.
  Qed.
End Model.
