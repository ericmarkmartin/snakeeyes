From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import Ownership ObjectInit.
From SnakeEyes.CAPI Require Import Indexed Ternary Memory ObjectInit.
From SnakeEyes.Examples.ObjectInit Require Import Code.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState ReserveLink
  RawMemoryBlock InitFrame InitGraph GenericCode GenericTrack GenericWorker GenericZero GenericClients
  GenericGCStorage GenericGCModel GenericGCAlloc.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt slot : loc.
  Variable collecting word : Z -> iProp Σ.
  Local Notation m := (tracked_model profile interp).
  Local Notation runtime := (tracked_runtime γ e c d t interp error_class mt collecting word).
  Local Notation receiver := (tracked_class γ profile slot).
  Local Notation fresh := (instance_owner γ (gc_body_ticket (raw_ticket token))).
  Local Notation result := (alloc_postcondition c_target m runtime receiver NULL_loc fresh zero_byte).
  Local Notation entries := (tracked_entries e c d t interp slot collecting word).

  Theorem wp_tracked_alloc_raw a client malloc h i n cls l w :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    (allocations_count (collector w) + 1)%Z ∈ i32 ->
    val_to_Z i i64 = Some n -> profile cls = Some l -> generic_fits c_target l n ->
    fntbl_entry client (impl_client_generic_alloc slot) -∗ entries a malloc -∗
    raw_object_allocator token d malloc -∗ zero_block (zero_memory a) -∗
    receiver h cls -∗ runtime w None -∗
    WP call_index client h i {{ allocation_result (result h cls w l n) }}.
  Proof.
    iIntros (Hrt Hinc Hi Hl Hfit) "Hclient Hentries Hraw Hzero Hclass Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hi with "Hclient").
    iPoseProof (raw_object_malloc with "Hraw") as "Hmalloc".
    by iApply (wp_tracked_alloc with "Hentries Hmalloc Hzero Hclass Hw").
  Qed.

  Theorem wp_tracked_new_raw a client api malloc h args kw cls l w :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    (allocations_count (collector w) + 1)%Z ∈ i32 ->
    profile cls = Some l -> generic_fits c_target l 0 ->
    fntbl_entry client (impl_client_generic_new api) -∗
    fntbl_entry api impl_PyType_GenericNew -∗ entries a malloc -∗
    raw_object_allocator token d malloc -∗ zero_block (zero_memory a) -∗
    receiver h cls -∗ runtime w None -∗
    WP call_three client h (val_of_loc args) kw {{ allocation_result (result h cls w l 0) }}.
  Proof.
    iIntros (Hrt Hinc Hl Hfit) "Hclient Hapi Hentries Hraw Hzero Hclass Hw".
    iApply (wp_forward_three _ _ PtrOp h (val_of_loc args) kw with "Hclient");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iPoseProof (raw_object_malloc with "Hraw") as "Hmalloc".
    by iApply (wp_tracked_new with "Hapi Hentries Hmalloc Hzero Hclass Hw").
  Qed.
End Clients.
