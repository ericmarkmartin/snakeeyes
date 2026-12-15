From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Memory Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import CountWord ReferenceCounts CFunctionFrame CFunctionStorage
  CFunctionCheck CFunctionClients CFunctionHeap CFunctionInstall CFunctionOrdinary CFunctionEcho
  CFunctionRoundtrip GCNewFrame GCFunction GCTrackFrame GCTrack GCFunctionTrack GCType GCNew
  GCInterpreter GCAllocFrame GCLinkFields GCScheduling GCLinkFrame GCAllocLink GCFunctionAlloc
  MemoryTable MemoryFrame MemoryApi MemoryGC.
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

  Local Notation head := (young_head interp).
  Local Notation collector_rest := (gc_rest rest collector t interp head).
  Local Notation runtime := (function_runtime γ η ptr outside collector_rest class_of).

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable A : namespace.
  Variable rt : loc.
  Variable tbl : allocator_table.

  Definition method_allocation :=
    function_request γ η ptr outside rest ordinary method extra no_memory invalid wrong
      (object_allocation_case token allocator scheduler t interp).

  Definition object_dispatch : iProp Σ :=
    (fntbl_entry (object_malloc allocator) (memory_body rt ObjectDomain MallocOp) ∗
      fixed_allocator A rt ObjectDomain tbl ∗
      malloc_callback (aligned_ticket token) ObjectDomain tbl)%I.

  Lemma dispatch_function_allocator e g :
    object_dispatch -∗ method_allocation e g -∗
    raw_function_allocator γ η ptr outside rest ordinary method extra no_memory invalid wrong
      t interp allocator scheduler e g.
  Proof.
    iIntros "(#Hmalloc & #Htable & #Hcallback) #Hoffer !>" (b k w Hkind) "Hw".
    iDestruct ("Hoffer" $! b k w with "[] Hw") as (flags Hplain) "[Hdata Hcases]"; first done.
    iExists flags. iSplit; first done. iFrame "Hdata".
    by iApply (wp_method_malloc with "Hmalloc Htable Hcallback Hcases").
  Qed.

  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Local Notation receiver := (counted_receiver γ ptr).

  (* Creation and invocation with real CPython dispatch and
     an independently specified object allocator backend. *)
  Theorem wp_create_echo_dispatch e g f ctor api direct dp h m d q self module p y w :
    convention_of (method_flags d) = Some OneArg ->
    ordinary_type e = getter_base (function_env f) ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    allocation_code collector allocator scheduler e g -∗
    object_dispatch -∗ method_allocation e g -∗
    echo_entries retain f direct -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d q -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ reference receiver p y -∗ runtime w None -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ echo_roundtrip γ η ptr outside collector_rest ordinary method (function_header extra) N address retain
          no_memory e f direct (MethodArgs dp h m NULL_loc) (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hkind Hbase)
      "Hctor Hentries Hcode Hdispatch Hcases Hdirect Hecho Hfields Hself Hmodule Hy Hw".
    iPoseProof (dispatch_function_allocator with "Hdispatch Hcases") as "Hraw".
    by iApply (wp_create_echo_alloc γ η ptr outside rest ordinary method extra no_memory
      invalid wrong collector t interp allocator scheduler N address retain e g f ctor api
      direct dp h m d q self module p y w Hkind Hbase with
      "Hctor Hentries Hcode Hraw Hdirect Hecho Hfields Hself Hmodule Hy Hw").
  Qed.
End Constructor.
