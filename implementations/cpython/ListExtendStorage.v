From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Binary PointerArray.
From SnakeEyes.CPython Require Import Fields ReferenceCounts SizeDispatch SequenceCheck
  ListCells ListSlots ListResizeFrame ListRows ListExtendFrame ListExtendSource
  ListExtendLoop ListExtendCopy ListExtendSpace ListExtendFast ListExtendMemory
  ListExtendCounts ListExtendView.

Local Open Scope Z_scope.

Section Storage.
  Context `{Countable Id, !refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id) (R S : iProp Σ).

  Definition extension_config e api is_list env r malloc :=
    (fntbl_entry api (extension_body e) ∗ extension_readers e is_list ∗
     extension_allocators token e env r malloc ∗ extension_retain e)%I.

  Definition extension_result is_list q t flags src frac w roots x header xs ys R S v :=
    (extension_view is_list q t flags src frac (ptr <$> ys) ∗
      ((⌜v = i2v (-1) i32 ∧ ys ≠ []⌝ ∗ stored_list token ptr x header xs ∗
        counts (sequence_heap w) roots ∗ R) ∨
       (⌜v = i2v 0 i32⌝ ∗ stored_list token ptr x header (xs ++ ys) ∗
        counts (sequence_heap w) (roots ⊎ list_to_set_disj ys) ∗ S)))%I.

  Theorem wp_extension_storage e api env r malloc is_list q t flags src frac
      w roots x header xs ys R S :
    items_live w ys ->
    extension_config e api is_list env r malloc -∗
    extension_view is_list q t flags src frac (ptr <$> ys) -∗
    stored_list token ptr x header xs -∗ counts (sequence_heap w) roots -∗
    (resize_report r R ∧ S) -∗
    WP call_pair api (ptr x) q
      {{ extension_result is_list q t flags src frac w roots x header xs ys R S }}.
  Proof.
    iIntros (Hlive) "(Hapi & Hreads & Hmemory & Hretain) (%Hflag & Hfields & Hlen & Hsrc)
      Hlist Hcounts Hservices".
    iApply (wp_list_extend_fast token _ _ _ _ _ _ _ (ptr <$> ys) _ Hflag
      with "Hapi Hreads Hfields Hlen").
    iIntros "Hfields Hlen".
    destruct (decide ((ptr <$> ys) = [])) as [Hempty|Hys].
    - have -> : ys = [] by destruct ys; [done|discriminate].
      rewrite /extension_result app_nil_r list_to_set_disj_nil right_id.
      iSplitL "Hfields Hlen Hsrc"; first by iFrame.
      iDestruct "Hservices" as "[_ HS]". iRight. by iFrame.
    - have Hnonempty : ys ≠ [] by intros ->.
      iDestruct "Hlist" as (base cap f Hf) "(Htype & Hflags & Hheader & Hslots)".
      rewrite /extension_payload decide_False; last done.
      iDestruct "Hsrc" as "[Hitems Harray]".
      iDestruct (slots_half_bound with "Hslots") as %Hx.
      iDestruct (pointer_array_half_bound with "Harray") as %Hy.
      have Hpos : 0 < Z.of_nat (length (ptr <$> ys)) by rewrite length_fmap;
        destruct ys; [done|rewrite /=; lia].
      have Hfit : 0 < Z.of_nat (length (ptr <$> xs)) + Z.of_nat (length (ptr <$> ys))
                   ≤ max_int i64 by lia.
      have Hn : 0 < Z.of_nat (length (ptr <$> ys)) < max_int i64 by lia.
      iExists base, cap, (ptr <$> xs), R, S. iSplit; first done.
      iSplitL "Hheader"; first by rewrite length_fmap.
      iFrame "Hslots".
      iSplitL "Hmemory Hservices".
      { by iApply (extension_space_from_memory _ _ _ _ _ _ _ _ _ _ _ _ Hn Hfit
          with "Hmemory Hservices"). }
      iSplit.
      + iIntros "Hheader Hslots HR". rewrite /extension_result.
        iSplitL "Hfields Hlen Hitems Harray".
        { rewrite /extension_view /extension_payload decide_False; last done. by iFrame. }
        iLeft. iFrame "Hcounts HR". iSplit; first done.
        iExists base, cap, f. rewrite length_fmap. by iFrame.
      + iIntros (fresh) "(Hsize & Hcap & Hdst) Hslots HS". iExists src, frac.
        rewrite /extension_copy. iFrame "Hslots Hdst Hfields Hitems Harray".
        iApply (extension_refs_run _ _ _ _ _ _ _ Hlive with "Hretain Hcounts").
        iIntros "Hcounts Hdst Hslots Hfields Hitems Harray".
        iModIntro. rewrite /extension_result.
        iSplitL "Hfields Hlen Hitems Harray".
        { rewrite /extension_view /extension_payload decide_False; last done. by iFrame. }
        iRight. iFrame "Hcounts HS". iSplit; first done.
        iExists fresh, (extension_capacity base (length (ptr <$> xs)) (length (ptr <$> ys)) cap), f.
        rewrite fmap_app length_app Nat2Z.inj_add !length_fmap. by iFrame.
  Qed.
End Storage.
