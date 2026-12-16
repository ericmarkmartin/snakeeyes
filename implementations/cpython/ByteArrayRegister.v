From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts BufferFillOwner
  BufferStorage BufferInstall BufferDescriptorCount BufferProviderCount
  ByteArrayExports ByteArrayHeap ByteArrayRuntime.

Local Open Scope Z_scope.

Section Registration.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.

  Local Notation runtime := (array_runtime d γ κ ptr outside rest fmt).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation fields := (view_fields ptr id (array_auxiliary d)).
  Local Notation ticket := (export_ticket γ κ).

  (* Register the retained owner once. Until CPython has incremented
     ob_exports we keep the receiver row open and do not expose runtime. *)
  Lemma register_array p x b w err :
    array_member d x = true -> live w x ->
    initialized owned id shareable_string p (ptr x) (Some x) b -∗ runtime w err ==∗
    ∃ old, ⌜0 ≤ old < max_int i64⌝ ∗ array_exports (ptr x) old ∗
      (array_exports (ptr x) (old + 1) -∗ runtime w err ∗
        active fields ticket p (Issued p x b)).
  Proof.
    iIntros (Hx Hlive)
      "[(#Hp & Hbuf & Hlen & Hitem & Hdim & Hshape & Hsteps & Hsub)
        [Howner [[%Hnz [_ Hroot]] [Hro [Hformat Hint]]]]] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
    iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hrest)".
    iPoseProof (installed_suffix (T:=loc) (Id:=Id) (B:=loc) shareable_string
      $! p (Issued p x b) with "[Hshape Hsteps Hsub Hformat Hint]") as "Htail".
    { rewrite /installed_fields /=. by iFrame. }
    iDestruct (fresh_descriptor with "Hreg Htail") as %Hfresh.
    iDestruct (provider_count_bound _ x with "Hreg") as %Hsafe.
    iDestruct (open_array_row _ _ _ _ _ Hx Hlive with "Hrows") as "(Hmeta & Hcount & Hclose)".
    set view := registration (Issued p x b).
    iMod (register_export _ _ _ p view Hfresh with "Hmap Hroot") as "[Hmap Hticket]".
    iModIntro. iExists (provider_count table x). iFrame "Hcount". iSplit; first done.
    iIntros "Hcount". iSplitR "Hbuf Hlen Hitem Hdim Howner Hro Hticket".
    - iExists roots. iFrame "Hstore Hlow Hhigh". iExists (<[p:=view]>table).
      iFrame "Hmap Hslots Hrest". iSplitL "Hreg Htail".
      + rewrite /view_registry big_sepM_insert; last done. by iFrame "Hp Htail Hreg".
      + iApply ("Hclose" with "[] Hmeta Hcount"). iPureIntro.
        by apply (provider_count_insert table p view).
    - iFrame "Hticket". rewrite /view_fields /array_auxiliary /=.
      by iFrame "Hp Hbuf Hlen Hitem Hdim Howner Hro".
  Qed.

  (* The descriptor's address is available again only after retiring
     its ticket. The physical release slot still owes the decrement. *)
  Lemma retire_array p i w err :
    active fields ticket p i -∗ runtime w err ==∗
    ∃ old, ⌜0 < old⌝ ∗ array_exports (ptr (provider i)) old ∗
      (array_exports (ptr (provider i)) (old - 1) -∗ release_space p ∗
        owned (ptr (provider i)) (provider i) ∗ runtime w err).
  Proof.
    iIntros "Hactive Hw".
    iDestruct (known_array_owner with "Hactive Hw") as %(Hx & Hlive & Hticket).
    iDestruct "Hactive" as "[(#Hp & Hlen & _ & Howner & Hbuf & Hitem & Hro & Hdim & _) Hticket]".
    iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
    iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hrest)".
    iEval (rewrite Hticket) in "Hticket".
    iDestruct (ticket_registered with "Hmap Hticket") as %Hp.
    iEval (rewrite /view_registry (big_sepM_delete _ table p _ Hp)) in "Hreg".
    iDestruct "Hreg" as "[[_ Htail] Hreg]".
    iDestruct (open_array_row _ _ _ _ _ Hx Hlive with "Hrows") as "(Hmeta & Hcount & Hclose)".
    iMod (retire_export with "Hmap Hticket") as "[Hmap Hroot]".
    have [Hpos Hdown] := provider_count_delete _ _ _ Hp.
    iModIntro. iExists (provider_count table (provider i)). iFrame "Hcount". iSplit; first done.
    iIntros "Hcount". iSplitL "Hbuf Howner Hlen Hitem Hro Hdim Htail".
    { by iApply (recover_space with "Hp Hbuf Howner Hlen Hitem Hro Hdim Htail"). }
    iSplitL "Hroot"; first by iFrame.
    iExists roots. iFrame "Hstore Hlow Hhigh". iExists (delete p table).
    iFrame "Hmap Hreg Hslots Hrest". by iApply ("Hclose" with "[] Hmeta Hcount").
  Qed.
End Registration.
