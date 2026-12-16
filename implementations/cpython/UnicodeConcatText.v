From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SequenceCheck Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeEmpty
  UnicodeNewFrame UnicodeAllocation UnicodeAllocator UnicodeNewStorage UnicodePayload
  UnicodeJoinFrame UnicodeJoinAllocate UnicodeJoinCopy UnicodeJoinSource UnicodeJoinSources
  UnicodeCopyFrame UnicodeCopyViews UnicodeCopyUnits UnicodeCopyWriter UnicodeJoinText
  UnicodeConcatReserve UnicodeConcatPlain.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Concat.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition uc_text_result new refs p q x y a b w v :=
    (uj_sources p q x y ∗ unicode_space (failure w ∗ low_count (nu_type new) refs)
      (λ r, uj_plain token new r (uj_class x y) (a ++ b) ∗
        low_count (nu_type new) (incremented refs) ∗ heap w None) v)%I.

  (* The inputs can use different layouts and storage widths.
     The success value owns the native encoding of a ++ b in the
     class selected by the extracted maximum calculation. *)
  Theorem wp_client_concat_text client api env rt (p q : loc) flags x y a b new h N runtime tbl
      ascii e links refs w :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    uj_text x a -> uj_text y b -> uj_aligned p x -> uj_aligned q y ->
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
      uc_text_result new refs p q x y a b w v }}.
  Proof.
    iIntros (Hflags Hp Hq Hx Hy Hap Haq Hn Hrt)
      "Hclient Hcode Hrt Htypes Hsrc Hread Hfirst Hsecond Hsvc Hcount Hentries Hheap".
    iPoseProof (uj_write_text token _ _ _ new p q _ _ _ _ Hx Hy Hap Haq
      with "Hfirst Hsecond") as "Hwrite".
    iPoseProof (wp_client_concat_with token oom gc d t interp cls mt
      client api env rt p q flags x y new h N runtime tbl ascii (cc_kind e) _ refs w
      Hflags Hp Hq Hn Hrt with "Hclient Hcode Hrt Htypes Hsrc Hread Hwrite Hsvc Hcount Hentries Hheap")
      as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Htypes & Hsrc & Hout)".
    iFrame "Htypes Hsrc". iDestruct "Hout" as "[Hfail|Hok]"; first by iLeft.
    iDestruct "Hok" as (r) "(%Hv & Htest & Hrecord & Hcount & Hheap)".
    have [Htotal Hfit] := uj_text_pair _ _ _ _ Hx Hy.
    iRight. iExists r. iFrame "Htest Hcount Hheap". iSplit; first done.
    rewrite /uj_plain -Htotal. iFrame "Hrecord". iPureIntro.
    split; last done. exact (uj_valid _ _ Hfit).
  Qed.
End Concat.
