From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import CharAddress UnicodeEmpty Increment ReferenceCounts ConstantCounts.

Local Open Scope Z_scope.

Inductive cached_text (rt : loc) : list Z -> loc -> Prop :=
| CacheEmpty : cached_text rt [] (empty_unicode rt)
| CacheByte n : 0 ≤ n < 256 -> cached_text rt [n] (char_cache rt n).

Section Cache.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* Cache selection computes an address. The representation, independently,
     identifies its text and grants one more logical root. *)
  Definition text_cache rt :=
    (□ ∀ data p w, ⌜cached_text rt data p⌝ -∗ runtime w None ={⊤}=∗
      ∃ x, ⌜p.2 ≠ 0 ∧ build model data w (Returned x) w⌝ ∗ owned p x ∗ runtime w None)%I.

  Lemma wp_cached_text rt data p w e :
    cached_text rt data p ->
    text_cache rt -∗ runtime w None -∗ WP e {{ v, ⌜v = val_of_loc p⌝ }} -∗
    WP e {{ v, ∃ x, ⌜v = val_of_loc p ∧ build model data w (Returned x) w⌝ ∗
      new_ref_result runtime owned (Returned x) w v }}.
  Proof.
    iIntros (Hcached) "#Hcache Hw Hrun". iApply wp_fupd.
    iApply (wp_wand with "Hrun"). iIntros (v ->).
    iMod ("Hcache" $! data p w with "[//] Hw") as (x [Hnz Hstep]) "[Hx Hw]".
    iModIntro. iExists x. iSplit; first done. iFrame "Hw".
    iExists p. iFrame. iPureIntro. by rewrite val_to_of_loc.
  Qed.
End Cache.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable model : text_model (object_heap Id) Id E.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable rt : loc.

  Definition cached_counts :=
    (low_count (empty_unicode rt) (max_int u32) ∗
      [∗ list] i ∈ seq 0 256, low_count (char_cache rt (Z.of_nat i)) (max_int u32))%I.

  Definition initialized_text w :=
    ∀ data p, cached_text rt data p ->
      ∃ x, live w x ∧ ptr x = p ∧ build model data w (Returned x) w.

  Definition cache_runtime w err :=
    (⌜initialized_text w⌝ ∗ cached_counts ∗ counted_runtime γ ptr outside rest w err)%I.

  Lemma open_cached_count data p :
    cached_text rt data p -> cached_counts -∗
    low_count p (max_int u32) ∗ (low_count p (max_int u32) -∗ cached_counts).
  Proof.
    iIntros (Hcached) "[Hempty Hchars]". destruct Hcached as [|n Hn].
    - iFrame "Hempty". iIntros "Hempty". by iFrame.
    - have Hin : Z.to_nat n ∈ seq 0 256 by apply elem_of_seq; lia.
      iDestruct (big_sepL_elem_of_acc _ _ _ Hin with "Hchars") as "[Hn Hrestore]".
      rewrite Z2Nat.id; last lia. iFrame "Hn". iIntros "Hn".
      iFrame "Hempty". by iApply "Hrestore".
  Qed.

  Theorem counted_text_cache :
    ⊢ text_cache model cache_runtime (counted_owned γ ptr) rt.
  Proof.
    iIntros "!>" (data p w Hcached) "(%Hinit & Hcounts & Hw)".
    destruct (Hinit data p Hcached) as (x & Hlive & Heq & Hbuild).
    iDestruct (open_cached_count _ _ Hcached with "Hcounts") as "[Hsat Hclose]".
    subst p. iAssert (⌜(ptr x).2 ≠ 0⌝)%I as %Hnz.
    { iDestruct "Hsat" as "[#Hb _]". iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
      rewrite /min_alloc_start in Hmin. iPureIntro. lia. }
    iPoseProof (retain_live γ ptr outside rest w x None Hlive with "Hw") as "Hcount".
    iMod (saturated_retain with "Hsat Hcount") as "[Hsat [Hx Hw]]". iModIntro.
    iExists x. iFrame "Hx". iSplit; first done. iSplit; first done.
    iSplitR "Hw"; last done. by iApply "Hclose".
  Qed.
End Counts.
