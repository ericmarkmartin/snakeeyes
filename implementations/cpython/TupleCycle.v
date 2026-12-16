From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Increment ListRuntime ListRuntimeAddresses SequenceCheck GCTrackFrame NoMemoryGuard
  ReserveState ReserveHeap TupleCollectModel TupleCommit TupleListApi TupleReserve
  TupleCachedClients TupleInspect TupleCacheInspect TupleAliases.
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

  (* The two elements are references to the list itself. The copy and
     the promoted second element therefore alias the original receiver.
     After releasing the two caller roots the tuple still owns the list. *)
  Theorem wp_cached_self_pair cache c client api e flags source h w x drop :
    payloads w !! source = Some (h, Published ListPayload [source;source]) ->
    ¬ resident source -> feature flags (1 ≪ 26) = true ->
    fntbl_entry client (impl_client_list_tuple api) -∗ copy_entries c api -∗
    hit cache (cp_alloc c) (cp_array c) w 2 x -∗ inspection_code e -∗
    type_flags (ptr cls) flags -∗ tuple_drop drop -∗ root γ source -∗ runtime w None -∗
    WP call_ptr client (ptr source) {{ out,
      ⌜out = val_of_loc (ptr x) ∧ new_tuple_at effects w x⌝ ∗
      WP call_ptr (inspect_size_client e) (ptr x) {{ size, ⌜val_to_Z size ssize_t = Some 2⌝ ∗
        WP call_index (inspect_ref_client e) (ptr x) (i2v 1 ssize_t) {{ v,
          ⌜v = val_of_loc (ptr source)⌝ ∗ type_flags (ptr cls) flags ∗
          row x [source;source] ∗ root γ x ∗
          ∃ n, ⌜6 ≤ n⌝ ∗ low_count (ptr source) n ∗
            (low_count (ptr source) n -∗ WP Call (Val drop) [Val v] {{ _,
              WP call_ptr drop (ptr source) {{ _,
                runtime (copied effects w TuplePayload x [source;source]) None }} }}) }} }} }}.
  Proof.
    iIntros (Hrow Hnr Hflags) "Hclient Hcopy Hbucket Hinspect Hflags #Hdrop Hroot Hw".
    iDestruct (list_runtime_facts with "Hw") as %[Hconsistent _].
    have Hsource := public_contents effects _ _ _ _ _ Hrow.
    iPoseProof (wp_cached_copy_then_inspect token γ η ptr outside resident effects env track d t
      interp error_class mt cache c client api e [source;source] flags (ptr source)
      (i2v 1 ssize_t) source w 1 source x Hsource eq_refl eq_refl Hflags
      with "Hclient Hcopy Hbucket Hinspect Hflags [Hroot] Hw") as "Hrun".
    { iSplit; first done. by iLeft. }
    iApply (wp_wand with "Hrun"). iIntros (out) "(%Hout & [_ [Hroot|%Hr]] & Hrun)"; last contradiction.
    iSplit; first done. have Hedges := self_pair_edges effects _ _ _ _ Hconsistent Hrow (proj2 Hout).
    iApply (wp_wand with "Hrun"). iIntros (size) "[$ Hrun]".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & $ & $ & $ & Hitem & Hw)".
    destruct Hv as [Hv Hnz].
    destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
    iSplit; first done.
    iDestruct (two_roots_four_edges _ _ _ _ _ _ _ _ _ _ Hedges
      with "Hroot Hitem Hw") as "(Hroot & Hitem & %n & %Hn & Hword & Hrestore)".
    iExists n. iFrame "Hword". iSplit; first done. iIntros "Hword".
    iPoseProof ("Hrestore" with "Hword") as "Hw".
    iPoseProof (wp_tuple_alias_drop _ _ _ _ _ _ _ drop source
      (copied effects w TuplePayload x [source;source]) None ltac:(lia)
      with "Hdrop Hitem Hw") as "Hfirst".
    iApply (wp_wand with "Hfirst"). iIntros (v) "Hw".
    iApply (wp_tuple_alias_drop with "Hdrop Hroot Hw"). lia.
  Qed.
End Cached.
