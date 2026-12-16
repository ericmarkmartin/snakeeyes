From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts BufferMethods
  BufferDescriptorCount BufferProviderCount BufferFillOwner ByteArrayHeap.

Local Open Scope string_scope.

Section Runtime.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.

  Definition array_receiver h x : iProp Σ :=
    (⌜array_member d x = true⌝ ∗ counted_receiver γ ptr h x)%I.

  Definition array_store w err : iProp Σ :=
    (∃ table, export_table κ table ∗ view_registry table ∗
       array_slots d ∗ array_rows d ptr table w ∗ format_runtime rest fmt w err)%I.

  Definition array_runtime := release_runtime γ ptr outside array_store.

  Lemma array_format :
    ⊢ byte_format array_runtime shareable_string fmt.
  Proof.
    iIntros "!>" (w) "Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
    iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hrest)".
    iDestruct (shared_byte_format rest fmt with "Hrest") as "($ & $ & Hrest)".
    iExists roots. iFrame "Hstore Hlow Hhigh". iExists table. by iFrame.
  Qed.

  Lemma known_array h x w err :
    array_receiver h x -∗ array_runtime w err -∗
    ⌜h = ptr x ∧ array_member d x = true ∧ live w x⌝.
  Proof.
    iIntros "[%Hx [-> Hfact]] Hw".
    iDestruct "Hfact" as (q o) "Hfact". iDestruct "Hw" as (roots) "[Hstore _]".
    iDestruct (object_lookup with "Hstore Hfact") as %Ho.
    iPureIntro. split; first done. split; first done. by exists o.
  Qed.

  Local Notation fields := (view_fields ptr id (array_auxiliary d)).
  Local Notation ticket := (export_ticket γ κ).

  Lemma known_array_owner p i w err :
    active fields ticket p i -∗ array_runtime w err -∗
    ⌜array_member d (provider i) = true ∧ live w (provider i) ∧ ticket_id i = p⌝.
  Proof.
    iIntros "[Hfields Hticket] Hw".
    iDestruct "Hfields" as "(_ & _ & _ & _ & _ & _ & _ & _ & %Hmeta)".
    iDestruct "Hw" as (roots) "[Hstore _]".
    iDestruct (exporter_live with "Hstore Hticket") as %Hlive.
    destruct Hmeta. done.
  Qed.

  Lemma open_array w err x :
    array_member d x = true -> live w x ->
    array_runtime w err -∗ array_metadata d ptr x ∗ array_slots d ∗
      (array_metadata d ptr x -∗ array_slots d -∗ array_runtime w err).
  Proof.
    iIntros (Hx Hlive) "Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
    iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hrest)".
    iDestruct (open_array_row _ _ _ _ _ Hx Hlive with "Hrows") as "(Hmeta & Hcount & Hclose)".
    iFrame "Hmeta Hslots". iIntros "Hmeta Hslots".
    iExists roots. iFrame "Hstore Hlow Hhigh". iExists table.
    iFrame "Hmap Hreg Hslots Hrest". iApply ("Hclose" with "[] Hmeta Hcount").
    by iPureIntro; split.
  Qed.

  Lemma array_loan w err x (release : bool) (R : iProp Σ) :
    array_member d x = true -> live w x ->
    array_runtime w err -∗ R -∗
    buffer_loan (ptr x) (if release then "bf_releasebuffer" else "bf_getbuffer")
      (Some (if release then array_drop_slot d else array_get_slot d)) (R ∗ array_runtime w err).
  Proof.
    iIntros (Hx Hlive) "Hw HR".
    iDestruct (open_array _ _ _ Hx Hlive with "Hw") as
      "((%Hn & Hobj & Hlen & Hptr) & (Htable & Hget & Hrelease) & Hclose)".
    iExists (array_type d), (array_methods_table d).
    destruct release; simpl.
    - iSplitL "Hobj Htable Hrelease"; first by iFrame.
      iIntros "(Hobj & Htable & Hrelease)". iFrame "HR".
      by iApply ("Hclose" with "[$Hobj $Hlen $Hptr] [$Htable $Hget $Hrelease]").
    - iSplitL "Hobj Htable Hget"; first by iFrame.
      iIntros "(Hobj & Htable & Hget)". iFrame "HR".
      by iApply ("Hclose" with "[$Hobj $Hlen $Hptr] [$Htable $Hget $Hrelease]").
  Qed.
End Runtime.
