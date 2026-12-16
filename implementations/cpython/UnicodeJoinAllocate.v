From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve UnicodeClass UnicodeMaximum
  UnicodeAllocation UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeReserve.

Local Open Scope Z_scope.

Lemma storage_limit c : storage_for (class_limit c) = c.
Proof. by destruct c. Qed.

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  Definition uj_allocate api n c R K :=
    (∀ v u, ⌜val_to_Z v i64 = Some n⌝ -∗ ⌜val_to_Z u u32 = Some (class_limit c)⌝ -∗
       WP Call (Val api) [Val v; Val u] {{ unicode_space R K }})%I.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  Definition uj_failure e refs w :=
    (failure w ∗ low_count (nu_type e) refs)%I.

  Definition uj_created e refs w n c p :=
    (⌜n ≤ allocation_limit c⌝ ∗ new_owner token e p c n ∗
      low_count (nu_type e) (incremented refs) ∗ heap w None)%I.

  (* A fitting sum of character counts may still exceed the allocation
     limit after multiplying by the unit size and adding the header.
     Only successful calls may use the stronger arithmetic bound. *)
  Lemma uj_allocate_reserved e h api N rt tbl n c refs w :
    0 < n -> runtime_global h = reserve_runtime d ->
    new_services token e h api N rt tbl -∗ low_count (nu_type e) refs -∗
    recovery_entries oom gc d (nu_nomemory e) -∗ heap w None -∗
    uj_allocate api n c (uj_failure e refs w) (uj_created e refs w n c).
  Proof.
    iIntros (Hn Hrt) "Hsvc Hrefs Hentries Hheap". iIntros (v u Hv Hu).
    have Hm : class_limit c ≤ 1114111 by destruct c.
    destruct (decide (n ≤ allocation_limit c)) as [Hok|Hbig].
    - iPoseProof (wp_new_from_reserve oom gc d t interp cls mt token e h api N rt tbl
        _ _ _ _ _ _ Hv Hu Hn Hm Hrt with "Hsvc Hrefs Hentries Hheap") as "Hcall".
      rewrite storage_limit. iApply (wp_wand with "Hcall"). iIntros (r) "[Hfail|Hok]".
      + by iLeft.
      + iDestruct "Hok" as (p Hp) "[Hlive Hcreated]". iRight. iExists p. by iFrame.
    - have Hsize : max_int i64 < allocation_size (storage_for (class_limit c)) n.
      { rewrite storage_limit. have := allocation_limit_exact c n. lia. }
      iDestruct "Hsvc" as "[[Hfn _] _]".
      iPoseProof (wp_new_overflow_reserved oom gc d t interp cls mt e api
        _ _ _ _ _ Hv Hu Hn Hm Hsize with "Hfn Hentries Hheap") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hfailure]".
      iLeft. iFrame. by iPureIntro; apply val_to_of_loc.
  Qed.
End Allocate.
