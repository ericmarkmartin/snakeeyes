From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import SequenceCheck Increment GCHeader GCTrackFrame
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitGraph InitReserve
  UnicodeClass UnicodeData UnicodeNewFrame UnicodeNewStorage UnicodeJoinFrame
  UnicodeJoinSource UnicodeJoinAllocate UnicodeFromObject UnicodeFromSubtype
  UnicodeCloneAllocate.
Require SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).
  Local Notation failure := (recovered oom gc d t interp cls mt).

  (* Copy a nonempty subtype to a freshly initialized plain string.
     The physical source, payload bytes and input type remain available
     on both the success and reserved MemoryError paths. *)
  Theorem wp_client_subtype_reserved client e f g new h N rt tbl ascii links
      p (tp : loc) flags uflags x refs w :
    tp.2 ≠ (uf_type f).2 -> feature flags (1 ≪ 28) = true ->
    0 < ui_length x -> nu_type new = uf_type f -> runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_from_object (uc_from e)) -∗
    uf_subtype_entries e f g -∗
    clone_entries (uc_common e) g ascii links x (CompactData (class_ascii (ui_class x))) -∗
    uf_types p tp (uf_type f) flags uflags -∗ uj_source p x -∗
    new_services token new h (uj_new (uc_common e)) N rt tbl -∗
    low_count (uf_type f) refs -∗ recovery_entries oom gc d (nu_nomemory new) -∗
    heap w None -∗
    WP call_ptr client p {{ r, uf_types p tp (uf_type f) flags uflags ∗
      clone_result token new p x (failure w ∗ low_count (uf_type f) refs)
        (λ _, low_count (uf_type f) (incremented refs) ∗ heap w None) r }}.
  Proof.
    iIntros (Hsub Hflags Hn Htype Hrt)
      "Hclient Hapi Hcopy Htypes Hsrc Hsvc Hcount Hentries Hheap".
    iApply (wp_client_from_subtype _ _ _ _ _ _ _ _ _ Hsub Hflags with "Hclient Hapi Htypes").
    iEval (rewrite -Htype) in "Hcount". rewrite -Htype.
    iApply (clone_fresh with "Hcopy Hsrc").
    by iApply (uj_allocate_reserved token oom gc d t interp cls mt new h _ N rt tbl
      _ _ _ _ Hn Hrt with "Hsvc Hcount Hentries Hheap").
  Qed.
End Client.
