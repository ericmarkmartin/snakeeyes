From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import MethodDef Reference CFunctions.
From SnakeEyes.CPython Require Import Increment ReferenceCounts CFunctionFrame CFunctionStorage
  CFunctionHeap CFunctionInstall CFunctionCheck CFunctionClients CFunctionOrdinary CFunctionEcho
  CFunctionRoundtrip FreshStorage GCHeader GCType GCNewFrame GCNew GCFunction GCTrackFrame GCFunctionTrack
  GCLinkFields GCLinks GCAllocFrame MemoryTable MemoryFrame MemoryApi MemoryGC
  NoMemoryGuard ReserveState ReservePool ReserveHeap ReserveRemainder ReserveLink ReserveAllocation
  ReserveConstructor Thread Indicator Raised SequenceCheck VectorFields VectorBuiltin
  BuiltinVectorFrame CheckCallFrame RecursionBudget RecursionOverflow BuiltinEchoEntries
  BuiltinBudget BuiltinRepeatClient.
From SnakeEyes.Examples.CFunctions Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Repeat.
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
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Variable env : builtin_vector_symbols.
  Variable q : Qp.
  Variable n : Z.
  Variable rec : recursion_symbols.
  Variable vector : vector_symbols.
  Variable checker : check_symbols.

  Local Notation rest := (constructor_rest collecting word e c d t interp cls mt f g flags w z).
  Local Notation state := (gc_rest rest c t interp head).
  Local Notation tls := (thread_tls c).
  Local Notation cls_of := (λ _ : loc, cls).

  Definition reserve_echo_extra err : iProp Σ :=
    (thread_cell tls t -∗ (∃ p, indicator_view (λ _ : unit, cls_of) t tt err p) -∗ state err)%I.

  Definition reserve_budget := (recursion_cells t n 0 ∗ echo_token env q)%I.

  (* Reuse the thread pointer and clear indicator already owned by
     the memory-error reserve. The returned continuation closes that
     same reserve around the post-construction GC generation. *)
  Lemma reserve_echo_resources :
    ⊢ repeat_resources cls_of tls t reserve_echo_extra env q n state reserve_budget.
  Proof.
    iIntros "(Hctx & Hobjects & Htype & Hcontrols & Hreserve) [Hcells Hmsg]".
    iDestruct "Hobjects" as (objects) "Hobjects".
    iDestruct ("Hreserve" with "Hctx Hobjects")
      as "(Hclass & Hpending & (#Hb & Htls & Hfield) & Hpool)".
    iDestruct "Hpending" as (v) "[Hpending %Hv]".
    iSplitL.
    - rewrite /echo_outer /function_thread. iFrame "Htls Hcells Hmsg".
      iSplitL "Hpending".
      { iExists NULL_loc, v. by iFrame. }
      iIntros "Htls Hview". iDestruct "Hview" as (p v' Hv') "Hpending".
      iAssert (reserve_heap e c d t interp cls mt (ReserveWorld (free_errors w) objects) None)
        with "[Hclass Hpending Htls Hfield Hpool]" as "Hheap".
      { iFrame "Hclass". iSplitL "Hpending".
        - iExists v'. by iFrame.
        - rewrite /reserve_store. iFrame "Hpool". by iFrame. }
      iDestruct (open_generation with "Hheap") as "(Hctx & Hlist & Hrest)".
      rewrite /gc_rest /constructor_rest. iFrame "Hctx Htype Hcontrols Hrest". by iExists objects.
    - iIntros "(Htls & Hview & Hcells & Hmsg & Hclose)".
      iFrame "Hcells Hmsg". by iApply ("Hclose" with "Htls Hview").
  Qed.

  Local Notation loaded :=
    (ready γ η outside collecting word e c d t interp cls mt f g flags w z).
  Local Notation offset_field :=
    (int_field ordinary VectorCallCode.struct__typeobject "tp_vectorcall_offset" i64 48).

  (* Allocation and dispatch inspect the same tp_flags cell through
     two projected layouts. Split its original read share. *)
  Lemma reserve_vector_class h :
    feature flags vector_bit = true ->
    loaded h -∗ offset_field -∗ loaded h ∗ builtin_vector_class f OneArg flags.
  Proof.
    iIntros (Hfeature) "(Htable & (Hflags & Hsize & Hsat & Htracer) & Hcontrols & Hpool) Hoffset".
    iDestruct "Hflags" as "(#Hb & %Hl & Hword)".
    iDestruct "Hword" as (share v Hv) "[Hleft Hright]".
    iSplitL "Htable Hleft Hsize Hsat Htracer Hcontrols Hpool".
    - iFrame "Htable Hsize Hsat Htracer Hcontrols Hpool".
      iFrame "Hb". iSplit; first done. iExists (share/2)%Qp, v. by iFrame.
    - iSplit; first done. iSplitL "Hright"; last done.
      iSplit; first done. iSplit; first done. iExists (share/2)%Qp, v.
      iSplit; done.
  Qed.

  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation ticket := (method_block_ticket token).
  Local Notation payload := (untracked ptr outside ordinary method ticket f).
  Local Notation invalid := (λ (_ : method_def Fn) (_ : invalid_method) (_ : W) (_ : loc) (_ : W), False).
  Local Notation wrong := (λ (_ : loc) (_ : W) (_ : loc) (_ : W), False).

  (* The same reserved heap supplies allocation, GC insertion, TLS,
     exception checking and the class flag read on every later call. *)
  Theorem wp_create_repeat_reserved count vector_api call ctor api slot fn dp h m def share
      self module p y history :
    echo_symbols_agree env rec vector -> 0 <= n <= max_int i32 ->
    convention_of (method_flags def) = Some OneArg ->
    one_argument f = fn_loc slot -> address (method_code def) = fn_loc fn ->
    feature flags vector_bit = true -> plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    (∀ x, table_heap history !! x ≠ Some None) ->
    (∀ x, table_heap history !! x = None -> outside x = 0%nat) ->
    is_class (table_heap history) ordinary ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries f api -∗
    creation_code token collecting word e c d t interp f g -∗
    echo_caller_code tls env retain vector checker vector_api call slot -∗
    echo_recursion_code rec -∗ offset_field -∗ reserve_budget -∗
    fntbl_entry (address (method_code def)) (impl_client_echo retain) -∗
    method_fields address dp def share -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ reference receiver p y -∗ loaded history -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ repeated_result γ η ptr outside ordinary method (function_header ticket) N address retain
        state (exact_exhaustion interp w) reserve_budget count call f flags
        (MethodArgs dp h m NULL_loc) (Builtin def self module None) p y history }}.
  Proof.
    iIntros (Hnames Hn Hkind Hslot Hfn Hfeature Hflags Hinc Hlive Houtside Hcls)
      "Hctor Hentries #Hcode Hcall Hrec Hoffset Hbudget Hecho Hfields Hself Hmodule Hy Hready".
    iDestruct (reserve_vector_class _ Hfeature with "Hready Hoffset") as "[Hready Hclass]".
    iPoseProof "Hcode" as "[_ [#Htrack _]]".
    iPoseProof (reserve_storage γ η outside token collecting word e c d t interp cls mt f g flags w z
      history def self module Hflags Hinc Hlive Houtside Hcls with "Hcode Hready") as "Hnew".
    iPoseProof (function_gc_track (Fn:=Fn) γ η ptr outside rest ordinary method
      ticket c t interp head f with "Htrack") as "Htracked".
    iApply (wp_create_repeat γ η ptr outside ordinary method (function_header ticket)
      N address retain cls_of tls t reserve_echo_extra env q n rec vector checker state
      payload (exact_exhaustion interp w) invalid wrong reserve_budget count vector_api call
      f flags ctor api slot fn dp h m def share self module p y history Hnames Hn Hkind Hslot Hfn
      with "Hctor Hentries Hnew Htracked [] Hbudget Hcall Hrec Hclass Hecho Hfields Hself Hmodule Hy").
    iApply reserve_echo_resources.
  Qed.

  (* This specialization also instantiates the external memcpy model.
     The direct call path then needs only concrete function entries. *)
  Theorem wp_create_repeat_model count vector_api call ctor api slot fn dp h m def share
      self module p y history :
    echo_symbols_agree env rec vector -> 0 <= n <= max_int i32 ->
    convention_of (method_flags def) = Some OneArg ->
    one_argument f = fn_loc slot -> address (method_code def) = fn_loc fn ->
    feature flags vector_bit = true -> plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    (∀ x, table_heap history !! x ≠ Some None) ->
    (∀ x, table_heap history !! x = None -> outside x = 0%nat) ->
    is_class (table_heap history) ordinary ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries f api -∗
    creation_code token collecting word e c d t interp f g -∗
    echo_model_code tls env retain vector checker vector_api call slot -∗
    echo_recursion_code rec -∗ offset_field -∗ reserve_budget -∗
    fntbl_entry (address (method_code def)) (impl_client_echo retain) -∗
    method_fields address dp def share -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ reference receiver p y -∗ loaded history -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ repeated_result γ η ptr outside ordinary method (function_header ticket) N address retain
        state (exact_exhaustion interp w) reserve_budget count call f flags
        (MethodArgs dp h m NULL_loc) (Builtin def self module None) p y history }}.
  Proof.
    iIntros (Hnames Hn Hkind Hslot Hfn Hfeature Hflags Hinc Hlive Houtside Hcls)
      "Hctor Hentries Hcode Hmodel".
    iPoseProof (link_echo_model with "Hmodel") as "Hcall".
    by iApply (wp_create_repeat_reserved count vector_api call ctor api slot fn dp h m def share
      self module p y history Hnames Hn Hkind Hslot Hfn Hfeature Hflags Hinc Hlive Houtside Hcls
      with "Hctor Hentries Hcode Hcall").
  Qed.
End Repeat.
