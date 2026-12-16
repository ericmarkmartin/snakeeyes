From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck SizeDispatch MemoryTable
  ObjectDrop ObjectRelease GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap
  UnicodeClass UnicodeNewFrame UnicodeModifiable UnicodeEmpty UnicodeJoinFrame UnicodeJoinMaximum
  UnicodeJoinSource UnicodeJoinText UnicodeCopyUnits UnicodeResizeGuard UnicodeMoveFrame
  UnicodeCacheEmpty UnicodeMoveAppend UnicodeDropBinding.
Require SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Append.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  Definition ud_ready api pv p new r flags c a q y b w :=
    (∃ env e helper links m copy methods N tbl u,
      ⌜ua_resize env = ur_worker (um_resize e) ∧ nu_type new = mo_base m ∧
       ua_type env = nu_type new ∧ um_runtime e = reserve_runtime d ∧
       feature flags (1 ≪ 28) = true ∧ p.2 ≠ (empty_unicode (um_runtime e)).2 ∧
       q.2 ≠ (empty_unicode (um_runtime e)).2 ∧ (0 < ui_count y)%nat ∧
       uj_text y b ∧ uj_aligned q y ∧ join_class c (ui_class y) = c ∧
       Z.of_nat (length a + ui_count y) ≤ allocation_limit c⌝ ∗
      um_append_entries token oom gc d api env e helper links m c y copy methods N tbl ∗
      ud_entries token (ua_dec env) e r u tbl ∗
      loc_in_bounds (um_runtime e) (ly_size UnicodeFromCode.struct_runtime) ∗
      pointer_word pv p ∗ uj_plain token new p c a ∗ uj_source q y ∗
      object_type q (nu_type new) ∗ object_type (empty_unicode (um_runtime e)) (nu_type new) ∗
      type_flags (nu_type new) flags ∗ object_slots (nu_type new) (re_slot r) (re_free r) ∗
      reserve_heap oom gc d t interp cls mt w None)%I.

  Definition ud_result pv new r flags c a q y b w :=
    um_appended token oom gc d t interp cls mt pv (reserve_runtime d) new r flags c a q y b w.

  (* The same CPython entry handles moving an old prefix and
     recovering from a failed resize with final release. *)
  Theorem wp_ud_append api pv p new r flags c a q y b w :
    ud_ready api pv p new r flags c a q y b w -∗
    WP call_pair api pv q {{ _, ud_result pv new r flags c a q y b w }}.
  Proof.
    iIntros "(%env & %e & %helper & %links & %m & %copy & %methods & %N & %tbl & %u & %Hcase &
      Hcode & Hdrop & Hrt & Hslot & Hobject & Hsource & Htag & Hempty & Hflags & Hslots & Hheap)".
    destruct Hcase as (Hresize & Hty & Hbase & Hrt & Hflags & Hp & Hq & Hpositive &
      Hy & Halign & Hclass & Hfit).
    iAssert (um_cache_entries e ∗ fixed_allocator N (um_runtime e) ObjectDomain tbl)%I
      as "#[Hcache Htable]".
    { iDestruct "Hcode" as "(_ & _ & _ & _ & (_ & _ & $ & _ & $ & _) & _)". }
    rewrite /ud_result -Hrt.
    iApply (wp_um_append token oom gc d t interp cls mt api env e helper links m r pv p new c a q y b
      copy methods flags N tbl w Hresize Hty Hbase Hrt Hflags Hp Hq Hpositive Hy Halign Hclass Hfit
      with "Hcode [Hdrop] Hrt Hslot Hobject Hsource Htag Hempty Hflags Hslots Hheap").
    by iApply (ud_bind with "Hdrop Hcache Htable").
  Qed.
End Append.
