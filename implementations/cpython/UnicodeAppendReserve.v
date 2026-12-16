From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SequenceCheck ReserveCells Increment SharedCount
  GCHeader GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap InitGraph InitReserve
  UnicodeClass UnicodeEmpty UnicodeNewFrame UnicodeAllocation UnicodeAllocator UnicodeNewStorage
  UnicodePayload UnicodeModifiable UnicodeJoinFrame UnicodeJoinAllocate UnicodeJoinCopy
  UnicodeJoinSource UnicodeJoinSources UnicodeConcatPlain UnicodeConcatReserve UnicodeAppendPair
  UnicodeAppendFresh UnicodeAppendShared UnicodeAppendFinish.
Require SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.

  Definition ua_space pv (F : iProp Σ) (K : loc -> iProp Σ) :=
    ((pointer_word pv NULL_loc ∗ F) ∨
      ∃ r, ⌜r ≠ NULL_loc⌝ ∗ pointer_word pv r ∗ K r)%I.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition ua_written pv new refs p q x y bytes n w :=
    (uj_sources p q x y ∗ count_words p (shared_step n) ∗
      ua_space pv (failure w ∗ low_count (nu_type new) refs)
        (λ r, unicode_record token new r (uj_class x y) (uj_count x y) bytes ∗
          low_count (nu_type new) (incremented refs) ∗ heap w None))%I.

  (* The first guard rejects shared references. Neither the hash
     reader nor the internal resize code is needed. The two outcomes
     both consume exactly one reference to the previous left value. *)
  Lemma wp_ua_reserved api e rt u dealloc pv p q flags x y n new h N runtime tbl
      ascii kind bytes refs w :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    1 < n -> 0 < uj_count x y ≤ max_int i64 -> runtime_global h = reserve_runtime d ->
    ua_pair_code api e rt -∗ loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    pointer_word pv p -∗ uc_types p q rt (nu_type new) flags -∗
    uj_sources p q x y -∗ count_words p n -∗
    unique_entries u (ua_modifiable e) -∗ decrement_code (ua_dec e) dealloc -∗
    uj_read_api (ua_common e) ascii kind -∗
    uj_pair_writer token (ua_common e) new p q x y bytes -∗
    new_services token new h (uj_new (ua_common e)) N runtime tbl -∗
    low_count (nu_type new) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗ heap w None -∗
    WP call_pair api pv q {{ _, uc_types p q rt (nu_type new) flags ∗
      ua_written pv new refs p q x y bytes n w }}.
  Proof.
    iIntros (Hflags Hp Hq Hn [Hpos Hlimit] Hrt)
      "Hcode Hrt Hslot Htypes Hsrc [Hlo Hhi] Hunique #Hdec #Hread Hwrite Hsvc Hcount Hentries Hheap".
    iApply (wp_ua_typed _ _ _ _ _ _ _ _ _ Hflags Hp Hq with "Hcode Hrt Hslot Htypes").
    iIntros "Hslot Htypes". iPoseProof "Hread" as "[#Hlen _]".
    iApply (ua_shared_measure _ _ _ _ _ _ _ n _ ltac:(lia) Hlimit
      with "Hlen Hunique Hsrc Hlo Hhi").
    iIntros "Hsrc Hlo Hhi".
    iPoseProof (uj_allocate_reserved token oom gc d t interp cls mt new h _ N runtime tbl
      _ (uj_class x y) _ _ Hpos Hrt with "Hsvc Hcount Hentries Hheap") as "Hmake".
    iApply (uj_fresh_pair with "Hread Hsrc Hmake"). iSplit.
    - iIntros "Hsrc Hfailure".
      iApply (ua_clear_shared _ _ _ _ _ _ Hn with "Hdec Hslot [$Hlo $Hhi]").
      iIntros "Hslot Hstep". iFrame "Htypes Hsrc Hstep". iLeft. by iFrame.
    - iIntros (r Hnz) "Hsrc (%Hfit & Howner & Hcount & Hheap)".
      iApply ("Hwrite" $! r _ Hfit with "Hsrc Howner"). iIntros "Hsrc Hrecord".
      iApply (ua_store_shared _ _ _ _ _ _ _ Hn with "Hdec Hslot [$Hlo $Hhi]").
      iIntros "Hslot Hstep". iFrame "Htypes Hsrc Hstep". iRight. iExists r. by iFrame.
  Qed.
End Reserve.
