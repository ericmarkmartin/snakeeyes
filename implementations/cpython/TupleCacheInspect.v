From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import ListRuntime SequenceCheck GCTrackFrame NoMemoryGuard
  ReserveState ReserveHeap TupleCollectModel TupleCommit TupleListApi TupleReserve
  TupleCachedClients TupleInspect TupleCacheExact.
From SnakeEyes.Examples.Collections Require Import Code.

Local Open Scope Z_scope.

Section Cached.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable env : oom_env.
  Variable track : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env track d t interp error_class mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident heap).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation row := (tuple_row γ η ptr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation hit := (cache_hit track d interp ptr outside effects).
  Implicit Types (w : sequence_world Id) (x y : Id) (ys : list Id).

  Theorem wp_cached_copy_then_inspect cache c client api e ys flags p iv source w i y x :
    storage_contents ListPayload w source = Some ys ->
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y -> feature flags (1 ≪ 26) = true ->
    fntbl_entry client (impl_client_list_tuple api) -∗ copy_entries c api -∗
    hit cache (cp_alloc c) (cp_array c) w (length ys) x -∗
    inspection_code e -∗ type_flags (ptr cls) flags -∗ receiver p source -∗ runtime w None -∗
    WP call_ptr client p {{ out,
      ⌜out = val_of_loc (ptr x) ∧ new_tuple_at effects w x⌝ ∗ receiver p source ∗
      WP call_ptr (inspect_size_client e) (ptr x) {{ size,
        ⌜val_to_Z size ssize_t = Some (Z.of_nat (length ys))⌝ ∗
        WP call_index (inspect_ref_client e) (ptr x) iv {{ v,
          ⌜val_to_loc v = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ type_flags (ptr cls) flags ∗
          row x ys ∗ root γ x ∗ root γ y ∗ runtime (copied effects w TuplePayload x ys) None }} }} }}.
  Proof.
    iIntros (Hsource Hi Hhit Hflags) "Hclient Hcopy Hbucket Hinspect Hflags Hp Hw".
    have Hys : ys ≠ [] by intros ->; rewrite /at_index in Hhit;
      destruct (i <? 0), (Z.to_nat i); discriminate.
    iPoseProof (wp_client_list_tuple_cache_exact token γ η ptr outside resident effects
      env track d t interp error_class mt cache c client api p source w ys x Hsource Hys
      with "Hclient Hcopy Hbucket Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun").
    iIntros (out) "(%Hout & $ & Hrow & Hroot & Hw)". destruct Hout as (-> & Hx & Hnr).
    iSplit; first done.
    by iApply (wp_fresh_tuple_inspect token γ η ptr outside resident heap effects
      e ys flags iv x _ i y Hi Hhit Hflags Hnr with "Hinspect Hflags Hrow Hroot Hw").
  Qed.
End Cached.
