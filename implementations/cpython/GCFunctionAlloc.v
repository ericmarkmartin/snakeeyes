From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import CountWord ReferenceCounts CFunctionFrame CFunctionStorage
  CFunctionCheck CFunctionClients CFunctionHeap CFunctionInstall CFunctionOrdinary CFunctionEcho
  CFunctionRoundtrip GCNewFrame GCFunction GCTrackFrame GCTrack GCFunctionTrack GCType GCNew
  GCInterpreter GCAllocFrame GCLinkFields GCScheduling GCLinkFrame GCAllocLink.
From SnakeEyes.Examples.CFunctions Require Import Code.

Section Constructor.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest : option E -> iProp Σ.
  Variable ordinary method : Id.
  Variable extra : loc -> iProp Σ.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Variable collector : track_env.
  Variable t interp : loc.
  Variable allocator : allocator_env.
  Variable scheduler : schedule_env.
  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation model := (implementation class_of no_memory invalid wrong).

  Local Notation head := (young_head interp).
  Local Notation collector_rest := (gc_rest rest collector t interp head).
  Local Notation runtime := (function_runtime γ η ptr outside collector_rest class_of).
  Local Notation base := (function_runtime γ η ptr outside rest class_of).
  Local Notation payload := (fresh_payload ptr outside ordinary method extra).

  Definition generation_state : iProp Σ :=
    (generation_field interp head ∗ ∃ objects, gc_generation head objects)%I.

  Lemma split_collector w err :
    runtime w err ⊣⊢ base w err ∗ track_context collector t interp head ∗
      (∃ objects, gc_generation head objects).
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (roots) "(Htable & Hcounts & Hctx & Hlist & Hrest)".
      iFrame "Hctx Hlist". iExists roots. by iFrame.
    - iIntros "(Hbase & Hctx & Hlist)".
      iDestruct "Hbase" as (roots) "(Htable & Hcounts & Hrest)".
      iExists roots. iFrame "Htable Hcounts". by iFrame.
  Qed.

  (* The allocator must assign a fresh logical identity to the physical
     storage, and identify the static type associated with this layout.
     It never supplies reference counts, fields, or list membership. *)
  Definition allocation_identity e (w : W) k p : iProp Σ :=
    let cls := if k is DefiningClass then method else ordinary in
    (extra p ∗ ∃ x, ⌜p = ptr x ∧ table_heap w !! x = None ∧ outside x = 0%nat ∧
      ptr cls = allocation_type e k ∧ is_class (table_heap w) cls⌝)%I.

  Definition function_request
      (allocate_storage : convention -> (loc -> iProp Σ) -> iProp Σ -> iProp Σ) e g : iProp Σ :=
    (□ ∀ b k w, ⌜method_check b = Accepted k⌝ -∗ base w None -∗
      ∃ flags, let ty := allocation_type e k in let n := function_size k in
        ⌜plain_gc_flags flags⌝ ∗ gc_type_data g ty flags n ∗
        allocate_storage k
          (λ p, allocation_identity e w k p ∗ (gc_type_data g ty flags n -∗ base w None))
          (∃ err after, ⌜allocate model b k w (Raised err) after⌝ ∗
            (gc_type_data g ty flags n -∗ base after (Some err))))%I.

  Definition raw_function_allocator :=
    function_request (method_malloc allocator scheduler t interp).

  Lemma physical_function_allocator e g :
    allocator_entries allocator collector g -∗ link_entries allocator collector scheduler -∗
    raw_function_allocator e g -∗ function_allocator model runtime (payload e) e g.
  Proof.
    iIntros "#Halloc #Hlink #Hraw !>" (b k w Hcheck) "Hw".
    iDestruct (split_collector with "Hw") as "(Hbase & (Htls & Hfield & Hgen) & Hlist)".
    iDestruct ("Hraw" $! b k w with "[] Hbase") as (flags Hplain) "[Hdata Hmalloc]"; first done.
    iExists flags. iSplit; first done. iFrame "Hdata".
    iAssert (loc_in_bounds interp (ly_size GCAllocCode.struct__is)) as "#Hbound".
    { by iDestruct "Hgen" as "[$ _]". }
    iPoseProof (wp_gc_alloc_method _ _ _ _ (allocation_type e k)
      with "Halloc Hlink Hbound Htls Hfield Hmalloc") as "Hgc".
    iApply (gc_allocator_frame _ _ _ generation_state with "Hgc [$Hgen $Hlist]").
    - iIntros (p) "[Hgen Hlist]
        (Htls & Hfield & Hblank & Hclass & Hfresh & [Hextra Hid] & Hrestore)".
      iSplitL "Hblank Hclass Hfresh Hextra Hid".
      { iFrame "Hblank Hclass". by iFrame. }
      iIntros "Hdata". iApply split_collector. iFrame "Hlist".
      iSplitL "Hrestore Hdata"; first by iApply "Hrestore".
      by iFrame.
    - iIntros "[Hgen Hlist] (Htls & Hfield & Herr)".
      iDestruct "Herr" as (err after Hfailure) "Hrestore".
      iExists err, after. iSplit; first done. iIntros "Hdata".
      iApply split_collector. iFrame "Hlist".
      iSplitL "Hrestore Hdata"; first by iApply "Hrestore". by iFrame.
  Qed.

  Definition allocation_code e g : iProp Σ :=
    (gc_new_entries g (gc_new e) ∗ track_entries collector (gc_track e) ∗
     allocator_entries allocator collector g ∗ link_entries allocator collector scheduler)%I.

  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Local Notation receiver := (counted_receiver γ ptr).

  (* End-to-end from the raw memory request through initialization,
     tracking, publication, both pointer getters and callback dispatch. *)
  Theorem wp_create_echo_alloc e g f ctor api direct dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base (function_env f) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    allocation_code e g -∗ raw_function_allocator e g -∗
    echo_entries retain f direct -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ reference receiver p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ echo_roundtrip γ η ptr outside collector_rest ordinary method (function_header extra) N address retain
          no_memory e f direct (MethodArgs dp h m NULL_loc) (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase)
      "Hctor Hentries (Hnew & Htrack & Halloc & Hlink) Hraw Hdirect Hecho Hfields Hself Hmodule Hy Hw".
    iPoseProof (physical_function_allocator with "Halloc Hlink Hraw") as "Hmemory".
    by iApply (wp_create_echo_gc γ η ptr outside rest ordinary method extra no_memory
      invalid wrong collector t interp head N address retain e g f ctor api direct dp h m d q
      self module p y w Hkind Hbase with
      "Hctor Hentries Hnew Htrack Hmemory Hdirect Hecho Hfields Hself Hmodule Hy Hw").
  Qed.
End Constructor.
