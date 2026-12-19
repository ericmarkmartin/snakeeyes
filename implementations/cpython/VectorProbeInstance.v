From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeAdequacy NativeSpace NativeSliceCheck.
From SnakeEyes.Runtime Require Import NativeExamples.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices VectorCountCode
  Probe VectorCallCode VectorImage VectorProbe MemCopyModel.

Local Open Scope Z_scope.

Inductive probe_case := Disabled | EnabledNull | EnabledFunction.
Definition probe_flags s := if s is Disabled then 0 else 2048.
Definition probe_target s : option addr := if s is EnabledFunction then Some 256 else None.

Definition probe_object := slot 2 1536.
Definition probe_class := slot 3 1024.

(* The disabled class has no usable offset and its object stops
   after ob_type. Enabled classes use CPython's PyCFunction offset. *)
Definition probe_instance s :=
  replicate 8 MPoison ++ val_of_loc probe_class ++
  if s is Disabled then [] else
    replicate 32 MPoison ++ val_of_loc (pointer (probe_target s)).

Definition probe_offset s :=
  if s is Disabled then replicate 8 MPoison else i2v 48 i64.

Definition probe_descriptor s :=
  replicate 56 MPoison ++ probe_offset s ++ replicate 104 MPoison ++
    i2v (probe_flags s) u64 ++ replicate 240 MPoison.

Definition probe_base s :=
  {| hs_heap := heap_alloc 1536 (probe_instance s) 2 ∅;
     hs_allocs := <[2 := Allocation 1536 (length (probe_instance s)) true HeapAlloc]> ∅ |}.

Definition probe_heap s :=
  {| hs_heap := heap_alloc 1024 (probe_descriptor s) 3 (probe_base s).(hs_heap);
     hs_allocs := <[3 := Allocation 1024 416 true HeapAlloc]> (probe_base s).(hs_allocs) |}.

(* The mixed table also installs the relay, wrapper, dispatcher and
   argument-count helper. The lookup itself uses just four entries. *)
Definition probe_sites :=
  VectorSites (NoArgsSites 160 176 (slot 1 512)) 192 208 224 240 272
    probe_class ltac:(discriminate).
Definition probe_entries : gmap addr function :=
  <[80 := method_body symbols_here Relay]>
    (<[112 := wrapper (public_sites probe_sites)]>
      (<[176 := dispatch_body probe_sites]>
        (<[208 := impl__PyVectorcall_NARGS]> ∅))).

Definition probe_functions (other : gmap addr function) :=
  <[192 := VectorCallCode.impl__PyVectorcall_FunctionInline
    (fn_loc 448) (fn_loc 368) (fn_loc 464)]>
    (<[448 := VectorCallCode.impl_PyType_HasFeature]>
      (<[368 := VectorCallCode.impl_Py_TYPE]> (<[464 := memcpy_body]> other))).

Definition probe_start s :=
  {| st_heap := probe_heap s; st_fntbl := probe_functions probe_entries |}.

Lemma probe_included σ :
  probe_link 192 448 368 464 σ -> probe_functions ∅ ⊆ σ.(st_fntbl).
Proof.
  intros (Ha & Hb & Hc & Hd). rewrite map_subseteq_spec. intros a fn.
  rewrite /probe_functions !lookup_insert_Some lookup_empty.
  change (σ.(st_fntbl) !! 192 = Some (VectorCallCode.impl__PyVectorcall_FunctionInline
    (fn_loc 448) (fn_loc 368) (fn_loc 464))) in Ha.
  naive_solver.
Qed.

Lemma probe_code s : probe_link 192 448 368 464 (probe_start s).
Proof. by repeat split. Qed.

Lemma probe_valid s : heap_state_invariant (probe_heap s).
Proof.
  have Hb : alloc_new_block vacant_heap HeapAlloc probe_object (probe_instance s) (probe_base s).
  { refine (AllocNewBlock vacant_heap probe_object 2 HeapAlloc (probe_instance s) _ _ _ _).
    - done.
    - apply lookup_empty.
    - by destruct s; vm_compute.
    - intros a _. apply lookup_empty. }
  have Hsize : length (probe_descriptor s) = 416%nat by destruct s; vm_compute.
  refine (alloc_new_block_invariant _ _ _ _ _ _ (alloc_new_block_invariant _ _ _ _ _ Hb vacant_valid)).
  unfold probe_heap. rewrite -Hsize.
  refine (AllocNewBlock (probe_base s) probe_class 3 HeapAlloc (probe_descriptor s) _ _ _ _).
  - done.
  - done.
  - by destruct s; vm_compute.
  - intros p Hp. change (1024 ≤ p < 1024 + length (probe_descriptor s)) in Hp.
    unfold probe_base. cbn [hs_heap]. unfold heap_alloc.
    rewrite heap_update_lookup_not_in_range; [apply lookup_empty|lia].
Qed.

Lemma probe_image s :
  vector_image (probe_heap s) probe_object (probe_target s) probe_class
    (probe_flags s) 48 (i2v (probe_flags s) u64) (probe_offset s).
Proof.
  split.
  { exists 2,(Allocation 1536 (length (probe_instance s)) true HeapAlloc).
    by destruct s; vm_compute; repeat split. }
  split.
  { exists 3,(Allocation 1024 416 true HeapAlloc). by destruct s; vm_compute; repeat split. }
  split; first by unfold has_layout_loc, aligned_to; case_match; [exists 193|].
  split; first by unfold has_layout_loc, aligned_to; case_match; [exists 149|].
  split; first by destruct s; vm_compute.
  split.
  - destruct s; first done.
    all: split; first done.
    all: split; last done.
    all: unfold has_layout_loc, aligned_to; case_match; last done; by exists 135.
  - apply checked_slices. by destruct s; vm_compute.
Qed.
