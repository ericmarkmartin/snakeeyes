From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SequenceCheck Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeEmpty
  UnicodeNewFrame UnicodeAllocation UnicodeAllocator UnicodeNewStorage UnicodePayload
  UnicodeJoinFrame UnicodeJoinAllocate UnicodeJoinCopy UnicodeJoinSource UnicodeJoinSources
  UnicodeCopyFrame UnicodeCopyViews UnicodeCopyPair UnicodeConcatPlain.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Concat.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition uj_pair_writer u new p q x y bytes :=
    (∀ r R, ⌜uj_count x y ≤ allocation_limit (uj_class x y)⌝ -∗
      uj_sources p q x y -∗ new_owner token new r (uj_class x y) (uj_count x y) -∗
      (uj_sources p q x y -∗ unicode_record token new r (uj_class x y) (uj_count x y) bytes -∗ R) -∗
      uj_both u r p q (ui_count x) (ui_count y) R)%I.

  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition uc_result new refs p q x y bytes w v :=
    (uj_sources p q x y ∗ unicode_space (failure w ∗ low_count (nu_type new) refs)
      (λ r, unicode_record token new r (uj_class x y) (uj_count x y) bytes ∗
        low_count (nu_type new) (incremented refs) ∗ heap w None) v)%I.

  Lemma wp_client_concat_with client api env rt (p q : loc) flags x y new h N runtime tbl
      ascii kind bytes refs w :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    0 < uj_count x y ≤ max_int i64 -> runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_concat api) -∗ uc_regular_code api env rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uc_types p q rt (nu_type new) flags -∗ uj_sources p q x y -∗
    uj_read_api (uc_common env) ascii kind -∗
    uj_pair_writer (uc_common env) new p q x y bytes -∗
    new_services token new h (uj_new (uc_common env)) N runtime tbl -∗
    low_count (nu_type new) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_pair client p q {{ v, uc_types p q rt (nu_type new) flags ∗
      uc_result new refs p q x y bytes w v }}.
  Proof.
    iIntros (Hflags Hp Hq [Hpos Hlimit] Hrt)
      "Hclient Hcode Hrt Htypes Hsrc #Hread Hwrite Hsvc Hcount Hentries Hheap".
    iApply (wp_client_concat_regular _ _ _ _ _ _ _ _ _ Hflags Hp Hq
      with "Hclient Hcode Hrt Htypes").
    iPoseProof "Hread" as "[#Hlen _]".
    iApply (uj_measure_pair _ p q x y with "Hlen Hsrc"). iIntros "Hsrc".
    rewrite decide_False; last lia.
    iPoseProof (uj_allocate_reserved token oom gc d t interp cls mt new h _ N runtime tbl
      _ (uj_class x y) _ _ Hpos Hrt with "Hsvc Hcount Hentries Hheap") as "Hmake".
    iApply (uj_fresh_pair with "Hread Hsrc Hmake"). iSplit.
    - iIntros "Hsrc Hfailure". iFrame "Hsrc". iLeft. iFrame. by iPureIntro; apply val_to_of_loc.
    - iIntros (r Hnz) "Hsrc (%Hfit & Howner & Hcount & Hheap)".
      iApply ("Hwrite" $! r _ Hfit with "Hsrc Howner").
      iIntros "Hsrc (Hticket & (#Hb & Hfields & Htail) & Hbytes)".
      iFrame "Hsrc". iRight. iExists r. iSplit; first done. iSplitR.
      { iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia. }
      by iFrame "Hb ∗".
  Qed.

  (* Width equality allows mixed ASCII and Latin-1. The operands
     may alias when their field and payload permissions are split. *)
  Theorem wp_client_concat_reserved client api env rt (p q : loc) flags x y new h N runtime tbl
      ascii e links refs w :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    class_kind (ui_class x) = class_kind (ui_class y) ->
    0 < uj_count x y ≤ max_int i64 -> runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_concat api) -∗ uc_regular_code api env rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uc_types p q rt (nu_type new) flags -∗ uj_sources p q x y -∗
    uj_read_api (uc_common env) ascii (cc_kind e) -∗
    cc_entries (uj_copy (uc_common env)) e links x (uj_class x y) -∗
    cc_entries (uj_copy (uc_common env)) e links y (uj_class x y) -∗
    new_services token new h (uj_new (uc_common env)) N runtime tbl -∗
    low_count (nu_type new) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_pair client p q {{ v, uc_types p q rt (nu_type new) flags ∗
      uc_result new refs p q x y (ui_bytes x ++ ui_bytes y) w v }}.
  Proof.
    iIntros (Hflags Hp Hq Hwidth Hn Hrt)
      "Hclient Hcode Hrt Htypes Hsrc Hread Hfirst Hsecond Hsvc Hcount Hentries Hheap".
    iApply (wp_client_concat_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hflags Hp Hq Hn Hrt
      with "Hclient Hcode Hrt Htypes Hsrc Hread [Hfirst Hsecond] Hsvc Hcount Hentries Hheap").
    iIntros (r R Hfit) "Hsrc Howner Hnext".
    by iApply (wp_uj_both_same token _ _ _ r _ _ _ _ _ _ Hwidth Hfit
      with "Hfirst Hsecond Hsrc Howner Hnext").
  Qed.
End Concat.
