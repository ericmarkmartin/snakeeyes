From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import MethodDef Reference CFunctions.
From SnakeEyes.CPython Require Import Increment ReferenceCounts CFunctionFrame CFunctionStorage
  CFunctionHeap CFunctionInstall CFunctionCheck CFunctionClients CFunctionOrdinary CFunctionEcho
  CFunctionRoundtrip FreshStorage GCHeader GCType GCNewFrame GCNew GCFunction GCTrackFrame GCFunctionTrack
  GCLinkFields GCLinks GCAllocFrame MemoryTable MemoryFrame MemoryApi MemoryGC
  NoMemoryGuard ReserveState ReservePool ReserveHeap ReserveRemainder ReserveLink ReserveAllocation.
From SnakeEyes.Examples.CFunctions Require Import Code.

Local Open Scope Z_scope.

Section Constructor.
  Context {Fn : Type} `{!refinedcG Σ, !objectsG Σ loc, !ghost_mapG Σ loc (builtin loc Fn)}.
  Local Notation W := (function_world loc Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : loc -> nat.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable f : method_env.
  Variable g : gc_new_env.
  Variable flags : Z.
  Variable w : reserve_world.
  Variable z : collector_state.

  Local Notation ptr := (λ p : loc, p).
  Local Notation ordinary := (ordinary_type f).
  Local Notation method := (method_type f).
  Local Notation class_of := (@builtin_class loc Fn ordinary method).
  Local Notation head := (young_head interp).
  Local Notation table := (function_runtime γ η ptr outside (λ _ : option loc, emp)%I class_of).
  Local Notation type_data := (gc_type_data g ordinary flags (function_size OneArg)).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation heap := (reserve_heap e c d t interp cls mt).

  Definition method_block_ticket p :=
    token ObjectDomain (gc_head p) (method_extent OneArg).

  Definition constructor_rest (err : option loc) : iProp Σ :=
    let pool := if err is Some _ then consume_reserve w else w in
    let counter := if err is Some _ then z else after_link z in
    (type_data ∗ controls counter ∗
     reserve_remainder e c d t interp cls mt (free_errors pool) err)%I.

  Local Notation state := (gc_rest constructor_rest c t interp head).
  Local Notation runtime := (function_runtime γ η ptr outside state class_of).
  Local Notation payload := (untracked ptr outside ordinary method method_block_ticket f).

  Definition exact_exhaustion (before : W) (ex : loc) (after : W) :=
    ex = selected_error interp w ∧ after = before.
  Local Notation invalid := (λ (_ : method_def Fn) (_ : invalid_method) (_ : W) (_ : loc) (_ : W), False).
  Local Notation wrong := (λ (_ : loc) (_ : W) (_ : loc) (_ : W), False).
  Local Notation model := (implementation class_of exact_exhaustion invalid wrong).

  Definition creation_code : iProp Σ :=
    (gc_new_entries g (gc_new f) ∗ track_entries c (gc_track f) ∗
      ∃ a xdec dec inc init sched b get_type N tbl,
        recovery_code e c d a g xdec dec inc init ∗
        link_service c t interp collecting word a sched b get_type ∗
        fntbl_entry (object_malloc a) (memory_body (reserve_runtime d) ObjectDomain MallocOp) ∗
        fixed_allocator N (reserve_runtime d) ObjectDomain tbl ∗
        malloc_callback (aligned_ticket token) ObjectDomain tbl)%I.

  Definition ready (h : W) : iProp Σ :=
    (table h None ∗ type_data ∗ controls z ∗ heap w None)%I.

  (* Initialization and recovery can use the same global tracer
     field. Its read permission comes from the existing reserve. *)
  Lemma ready_shared h :
    runtime_global (initialize_env g) = reserve_runtime d ->
    table h None -∗ collector_flags ordinary flags -∗ basic_size ordinary (function_size OneArg) -∗
    low_count ordinary (max_int u32) -∗ controls z -∗ heap w None -∗ ready h.
  Proof.
    iIntros (Hrt) "Htable Hflags Hsize Hsat Hctrl (Hcls & Hp & Hctx & Hhead & Hnum &
      Hfree & Htype & Hcount & (#Hb & #Htr & %Hlayout & Hread) & Hgen & Hlist)".
    iDestruct "Hread" as (q) "[Ha Hb']".
    iFrame "Htable Hctrl". iSplitL "Hflags Hsize Hsat Ha".
    { rewrite /gc_type_data Hrt. iFrame "Hflags Hsize Hsat Hb Htr".
      iSplit; first done. by iExists (q/2)%Qp. }
    iFrame "Hcls Hp". rewrite /reserve_store.
    iFrame "Hctx Hhead Hnum Hfree Htype Hcount Hgen Hlist Hb Htr".
    iSplit; first done. by iExists (q/2)%Qp.
  Qed.

  Lemma finish_reserve h err :
    table h None -∗ type_data -∗
    controls (if err is Some _ then z else after_link z) -∗
    heap (if err is Some _ then consume_reserve w else w) err -∗ runtime h err.
  Proof.
    iIntros "Htable Htype Hctrl Hheap".
    iDestruct "Htable" as (roots) "(Hstore & Hcounts & _)".
    iDestruct (open_generation with "Hheap") as "(Hctx & Hlist & Hrest)".
    iExists roots. iFrame "Hstore Hcounts". rewrite /gc_rest /constructor_rest.
    iFrame "Hctx Htype Hctrl Hrest". by iExists _.
  Qed.

  Lemma reserve_storage (h : W) (def : method_def Fn) self module :
    plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    (∀ x, table_heap h !! x ≠ Some None) ->
    (∀ x, table_heap h !! x = None -> outside x = 0%nat) ->
    is_class (table_heap h) ordinary ->
    creation_code -∗ ready h -∗
    new_storage_once model runtime payload f (Builtin def self module None) OneArg h.
  Proof.
    iIntros (Hflags Hinc Hlive Houtside Hcls)
      "(Hgc & _ & Hcode) (Htable & Htype & Hctrl & Hheap)".
    iDestruct "Hcode" as (a xdec dec inc init sched b get_type N tbl)
       "(Hrecovery & Hlink & Hmalloc & Hallocator & Hcallback)".
    iPoseProof (wp_gc_new_reserved e c d t interp cls mt token collecting word a g xdec dec inc init
        sched b get_type ordinary OneArg w z N tbl (gc_new f) flags Hflags Hinc with
        "Hgc Htype Hrecovery Hlink Hmalloc Hallocator Hcallback Hheap Hctrl") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Htype [[-> [Herr Hctrl]]|Hok]]".
    - iLeft. iSplit; first done. iExists (selected_error interp w), h.
      iSplit; first by iPureIntro; split.
      by iApply (finish_reserve h (Some (selected_error interp w)) with "Htable Htype Hctrl Herr").
    - iDestruct "Hok" as (p)
        "(-> & %Hnz & Hobj & Hlow & Hupper & Hblank & Hclass & Hfresh & Htoken & Hheap & Hctrl)".
      iAssert (⌜table_heap h !! p = None⌝)%I as %Hfree.
      { iDestruct "Htable" as (roots) "(_ & Hcounts & _)".
        by iApply (fresh_address _ _ _ _ Hlive with "Hcounts Hlow"). }
      iDestruct "Htype" as "(Hf & Hsize & Hsat & Htracer)".
      iDestruct (split_saturation with "Hsat") as "[Hsat Hshare]".
      iRight. iExists p. iSplit; first done.
      iSplitL "Hlow Hupper Hshare Hfresh Htoken".
      { rewrite /GCFunctionTrack.untracked /before_tracking /fresh_payload /method_block_ticket.
        iFrame "Hlow Hupper Hshare Hfresh Htoken". iExists p. iPureIntro. repeat split; auto. }
      iSplitL "Hobj Hblank Hclass".
      { rewrite /fresh_method. by iFrame. }
      by iApply (finish_reserve h None with "Htable [$Hf $Hsize $Hsat $Htracer] Hctrl Hheap").
  Qed.

  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Local Notation receiver := (counted_receiver γ ptr).

  (* A single invocation needs headroom for one increment. No reusable
     allocation specification is assumed for future counter states. *)
  Theorem wp_create_echo_reserved link ctor api direct dp h m def q self module p y history :
    convention_of (method_flags def) = Some OneArg ->
    ordinary_type f = getter_base (function_env link) ->
    plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    (∀ x, table_heap history !! x ≠ Some None) ->
    (∀ x, table_heap history !! x = None -> outside x = 0%nat) ->
    is_class (table_heap history) ordinary ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries f api -∗
    creation_code -∗ echo_entries retain link direct -∗
    fntbl_entry (address (method_code def)) (impl_client_echo retain) -∗
    method_fields address dp def q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ reference receiver p y -∗ ready history -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ echo_roundtrip γ η ptr outside state ordinary method (function_header method_block_ticket)
          N address retain exact_exhaustion f link direct (MethodArgs dp h m NULL_loc)
          (Builtin def self module None) p y history }}.
  Proof.
    iIntros (Hkind Hbase Hflags Hinc Hlive Houtside Hcls)
      "Hctor Hentries #Hcode Hdirect Hecho Hfields Hself Hmodule Hy Hready".
    iPoseProof "Hcode" as "[_ [#Htrack _]]".
    iPoseProof (reserve_storage history def self module Hflags Hinc Hlive Houtside Hcls
      with "Hcode Hready") as "Hnew".
    iPoseProof (function_gc_track (Fn:=Fn) γ η ptr outside constructor_rest ordinary method
      method_block_ticket c t interp head f with "Htrack") as "Htracked".
    by iApply (wp_create_echo_once γ η ptr outside state ordinary method
      (function_header method_block_ticket) payload N address retain exact_exhaustion invalid wrong
      f link ctor api direct dp h m def q self module p y history Hkind Hbase with
      "Hctor Hentries Hnew Htracked Hdirect Hecho Hfields Hself Hmodule Hy").
  Qed.
End Constructor.
