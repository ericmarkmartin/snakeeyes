From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import Increment GCHeader GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitGraph InitReserve CreatedText UnicodeClass
  UnicodeNewFrame UnicodeAllocator UnicodeNewStorage UnicodeJoinAllocate UnicodeJoinText.

Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* An uninitialized payload is private until the copy or narrowing
     pass finishes. The allocation limit holds on the successful arm. *)
  Definition uk_space new xs c (K : loc -> iProp Σ) p :=
    (⌜character_count xs ≤ allocation_limit c⌝ ∗
      new_owner token new p c (character_count xs) ∗ K p)%I.

  Definition uk_make api new xs c (Φ : val -> iProp Σ) :=
    (∃ R K, uj_allocate api (character_count xs) c R (uk_space new xs c K) ∗
      ((R -∗ Φ (val_of_loc NULL_loc)) ∧
       (∀ p, uj_plain token new p c xs -∗ K p -∗ Φ (val_of_loc p))))%I.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition uk_result xs w v := (|={⊤}=> object_post inner owned (build model xs w) v)%I.

  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (uj_failure oom gc d t interp cls mt).

  (* The client supplies an interpretation of publishing a fully
     initialized object and of recording a failed allocation. There
     is no constructor call in either transition. *)
  Definition uk_funding new xs c w :=
    (∃ refs state, low_count (nu_type new) refs ∗ heap state None ∗
      ((failure new refs state ={⊤}=∗ unavailable_text model inner xs w) ∧
       (∀ p, uj_plain token new p c xs -∗ low_count (nu_type new) (incremented refs) -∗
         heap state None ={⊤}=∗ created_text model inner owned xs w p)))%I.

  Lemma uk_allocate_reserved new h api N rt tbl xs c w :
    0 < character_count xs -> runtime_global h = reserve_runtime d ->
    new_services token new h api N rt tbl -∗ recovery_entries oom gc d (nu_nomemory new) -∗
    uk_funding new xs c w -∗ uk_make api new xs c (uk_result xs w).
  Proof.
    iIntros (Hn Hrt) "Hsvc Hrecover (%refs & %state & Hrefs & Hheap & Hpublish)".
    iPoseProof (uj_allocate_reserved token oom gc d t interp cls mt new h api N rt tbl
      (character_count xs) c refs state Hn Hrt with "Hsvc Hrefs Hrecover Hheap") as "Halloc".
    iExists (failure new refs state),
      (λ _ : loc, (low_count (nu_type new) (incremented refs) ∗ heap state None)%I).
    iSplitL "Halloc"; first done. iSplit.
    - iDestruct "Hpublish" as "[Hbad _]". iIntros "Hfail".
      iMod ("Hbad" with "Hfail") as "Hout". iModIntro. by iApply unavailable_text_post.
    - iDestruct "Hpublish" as "[_ Hok]". iIntros (p) "Htext [Hrefs Hheap]".
      iMod ("Hok" with "Htext Hrefs Hheap") as "Hout". iModIntro. by iApply created_text_post.
  Qed.
End Allocate.
