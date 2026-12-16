From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Binary Indexed Forward.
From SnakeEyes.CPython Require Import SequenceCheck ReserveCells Increment SharedCount
  GCHeader GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap InitGraph InitReserve
  UnicodeClass UnicodeEmpty UnicodeNewFrame UnicodeAllocation UnicodeAllocator UnicodeNewStorage
  UnicodePayload UnicodeModifiable UnicodeJoinFrame UnicodeJoinSource UnicodeJoinSources
  UnicodeCopyFrame UnicodeCopyViews UnicodeCopyUnits UnicodeCopyWriter UnicodeJoinText
  UnicodeConcatPlain UnicodeAppendPair UnicodeAppendReserve.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Text.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition ua_text_result pv new rt flags refs p q x y a b n w :=
    (uc_types p q rt (nu_type new) flags ∗ uj_sources p q x y ∗ count_words p (shared_step n) ∗
      ua_space pv (failure w ∗ low_count (nu_type new) refs)
        (λ r, uj_plain token new r (uj_class x y) (a ++ b) ∗
          low_count (nu_type new) (incremented refs) ∗ heap w None))%I.

  Definition ua_text_storage api rt pv p q flags x y a b n new refs w :=
    (∃ env u dealloc h N runtime tbl ascii e links,
      ⌜feature flags (1 ≪ 28) = true ∧ p.2 ≠ (empty_unicode rt).2 ∧ q.2 ≠ (empty_unicode rt).2 ∧
        uj_text x a ∧ uj_text y b ∧ uj_aligned p x ∧ uj_aligned q y ∧
        1 < n ∧ 0 < uj_count x y ≤ max_int i64 ∧ runtime_global h = reserve_runtime d⌝ ∗
      ua_pair_code api env rt ∗ loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) ∗
      pointer_word pv p ∗ uc_types p q rt (nu_type new) flags ∗
      uj_sources p q x y ∗
      unique_entries u (ua_modifiable env) ∗ decrement_code (ua_dec env) dealloc ∗
      uj_read_api (ua_common env) ascii (cc_kind e) ∗
      cc_entries (uj_copy (ua_common env)) e links x (uj_class x y) ∗
      cc_entries (uj_copy (ua_common env)) e links y (uj_class x y) ∗
      new_services token new h (uj_new (ua_common env)) N runtime tbl ∗
      low_count (nu_type new) refs ∗ recovery_entries oom gc d (nu_nomemory new) ∗ heap w None)%I.

  Definition ua_text_ready api rt pv p q flags x y a b n new refs w :=
    (count_words p n ∗ ua_text_storage api rt pv p q flags x y a b n new refs w)%I.

  (* All three client wrappers can reuse this exact exported call. *)
  Theorem wp_ua_text api rt pv p q flags x y a b n new refs w :
    ua_text_ready api rt pv p q flags x y a b n new refs w -∗
    WP call_pair api pv q {{ _, ua_text_result pv new rt flags refs p q x y a b n w }}.
  Proof.
    iIntros "(Hwords & %env & %u & %dealloc & %h & %N & %runtime & %tbl & %ascii & %e & %links & %Hcase &
      Hcode & Hrt & Hslot & Htypes & Hsrc & Hunique & Hdec & Hread & Hfirst & Hsecond &
      Hsvc & Hcount & Hentries & Hheap)".
    destruct Hcase as (Hflags & Hp & Hq & Hx & Hy & Hap & Haq & Hn & Hsize & Hrt).
    iPoseProof (uj_write_text token _ _ _ new p q _ _ _ _ Hx Hy Hap Haq
      with "Hfirst Hsecond") as "Hwrite".
    iPoseProof (wp_ua_reserved token oom gc d t interp cls mt
      api env rt u dealloc pv p q flags x y n new h N runtime tbl ascii (cc_kind e) _ refs w
      Hflags Hp Hq Hn Hsize Hrt with
      "Hcode Hrt Hslot Htypes Hsrc Hwords Hunique Hdec Hread Hwrite Hsvc Hcount Hentries Hheap")
      as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Htypes & Hsrc & Hstep & Hout)".
    iFrame "Htypes Hsrc Hstep". iDestruct "Hout" as "[Hfail|Hok]"; first by iLeft.
    iDestruct "Hok" as (r) "(%Hv & Hslot & Hrecord & Hcount & Hheap)".
    have [Htotal Hfit] := uj_text_pair _ _ _ _ Hx Hy.
    iRight. iExists r. iFrame "Hslot Hcount Hheap". iSplit; first done.
    rewrite /uj_plain -Htotal. iFrame "Hrecord". iPureIntro.
    split; last done. exact (uj_valid _ _ Hfit).
  Qed.

  Theorem wp_client_append_text client api rt pv p q flags x y a b n new refs w :
    fntbl_entry client (Code.impl_client_append api) -∗
    ua_text_ready api rt pv p q flags x y a b n new refs w -∗
    WP call_pair client pv q {{ _, ua_text_result pv new rt flags refs p q x y a b n w }}.
  Proof.
    iIntros "Hclient Hready".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    by iApply (wp_ua_text with "Hready").
  Qed.
End Text.
