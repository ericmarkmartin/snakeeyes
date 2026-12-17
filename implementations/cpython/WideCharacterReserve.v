From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import Increment SequenceCheck GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReserveHeap InitReserve UnicodeClass UnicodeData UnicodeRows UnicodeNewFrame
  UnicodeNewStorage UnicodeReserve UnicodeAllocation UnicodeChar CharWrite CompactOrdinal
  CreatedText OrdinalApi.

Local Open Scope Z_scope.

Section Wide.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  (* The success continuation sees an initialized and readable
     singleton, the allocation ticket and the new type count.
     Failure publishes only an exception and leaves that count alone. *)
  Definition wide_funding new n R K :=
    (∃ refs flags state, ⌜feature flags (1 ≪ 28) = true⌝ ∗
      new_state new refs flags ∗ heap state None ∗
      ((failure state -∗ new_state new refs flags -∗ R) ∧
       (∀ p, new_live token new refs flags (heap state None) (storage_for n) 1 p -∗
         wide_row n p -∗ K p)))%I.

  Lemma wp_reserved_character e new h N rt tbl v n R K :
    val_to_Z v u32 = Some n -> 256 ≤ n ≤ 1114111 -> runtime_global h = reserve_runtime d ->
    new_services token new h (ch_new e) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗ wide_funding new n R K -∗
    WP allocate_character e v {{ unicode_space R (λ p, character_storage p n (K p)) }}.
  Proof.
    iIntros (Hv Hn Hrt) "Hsvc Hrecover (%refs & %flags & %state & %Hflags & Hstate & Hheap & Hpublish)".
    iPoseProof (new_reserve_paths oom gc d t interp cls mt new h state Hrt
      with "Hrecover Hheap") as "Hpaths".
    iPoseProof (wp_new_wide _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hn Hflags
      with "Hsvc Hstate Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[[Hnull [Hbad Hstate]]|Hok]".
    - iDestruct "Hpublish" as "[Hfail _]". iLeft. iFrame "Hnull".
      by iApply ("Hfail" with "Hbad Hstate").
    - iDestruct "Hpublish" as "[_ Hpublish]".
      iDestruct "Hok" as (p Hp) "(Htest & Hfresh & Hlive)". iRight. iExists p.
      iFrame "Htest". iSplit; first done.
      iDestruct (fresh_wide_storage with "Hfresh") as "(Hheader & Hcell & Hwrite)".
      iFrame "Hheader Hcell". iIntros (u Hu) "Hheader Hcell".
      iApply ("Hpublish" with "Hlive"). by iApply ("Hwrite" with "[] Hheader Hcell").
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition wide_budget new :=
    (□ ∀ n w, ⌜256 ≤ n ≤ 1114111⌝ -∗ inner w None -∗
      wide_funding new n (unavailable_text model inner [n] w)
        (created_text model inner owned [n] w))%I.

  Theorem wide_character_reserved e links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    new_services token new h (ch_new e) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗
    data_entries (ch_data e) links (CompactData false) -∗
    wide_budget new -∗ wide_character model inner owned e.
  Proof.
    iIntros (Hrt) "#Hsvc #Hrecover #Hdata #Hbudget".
    iApply (wide_character_data with "Hdata"). iIntros "!>" (v n w [Hv Hn]) "Hw".
    by iApply (wp_reserved_character _ _ _ _ _ _ _ _ _ _ Hv Hn Hrt
      with "Hsvc Hrecover (Hbudget [] Hw)").
  Qed.
End Wide.
