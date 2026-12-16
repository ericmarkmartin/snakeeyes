From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState
  InitReserve UnicodeClass UnicodeNewFrame UnicodeNewStorage UnicodeJoinText
  UnicodeSliceFrame UnicodeSliceLoan UnicodeKindFrame UnicodeSliceBuilders CachedText
  UnicodeFromASCII UnicodeSpanReserve UnicodeSpanCache UnicodeASCIIApi.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  Definition uk_budget new c :=
    (□ ∀ xs w, ⌜uj_fits c xs⌝ -∗ ⌜1 < character_count xs⌝ -∗ inner w None -∗
      uk_funding token model inner owned oom gc d t interp cls mt new xs c w)%I.

  Lemma uk_reserve_credit new h api N rt tbl c :
    runtime_global h = reserve_runtime d ->
    new_services token new h api N rt tbl -∗ recovery_entries oom gc d (nu_nomemory new) -∗
    uk_budget new c -∗ uk_credit token model inner owned api new c.
  Proof.
    iIntros (Hrt) "#Hsvc #Hoom #Hbudget !>". iIntros (xs w Hfit Hn) "Hw".
    iApply (uk_allocate_reserved token model inner owned oom gc d t interp cls mt
      new h api N rt tbl xs c w ltac:(lia) Hrt with "Hsvc Hoom").
    by iApply ("Hbudget" with "[] [] Hw").
  Qed.

  Definition uka_loans new rt :=
    (text_cache model inner owned rt ∗ uk_empty_loan inner rt ∗ uk_budget new CompactASCII)%I.

  (* The two branches that use cached data never take the allocator
     loan. No _PyUnicode_FromUCS* or kind callback is used here. *)
  Theorem wp_ascii_reserved_builder e f links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    uka_entries (ul_from_ascii e) f links new rt -∗
    new_services token new h (uka_new f) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗ uka_loans new rt -∗
    ul_builder model owned inner e CompactASCII.
  Proof.
    iIntros (Hrt) "Hcode Hsvc Hoom (Hcache & Hempty & Hbudget)".
    iPoseProof (uk_reserve_credit _ _ _ _ _ _ _ Hrt with "Hsvc Hoom Hbudget") as "#Hcredit".
    iPoseProof (wp_uka_api token model inner owned _ _ _ _ _ with "Hcode Hcache Hempty Hcredit") as "#Hapi".
    by iApply "Hapi".
  Qed.
End Reserve.
