From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Indexed Reference.
From SnakeEyes.CPython Require Import SequenceCheck ListRuntime ReferenceCounts LinkCounts GCTrackFrame
  NoMemoryGuard ReserveState ReserveHeap TupleCollectModel TupleCommit TupleReserve TupleAliases
  TupleFill TuplePublish TupleCreate TupleConstructionClients TupleCachedBuilder TupleInspect TupleObserve.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope Z_scope.

Section Pair.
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
  Local Notation row := (tuple_row γ η ptr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation hit := (cache_hit track d interp ptr outside effects).
  Implicit Types (w : sequence_world Id) (x y z : Id).

  Definition pair_program (create fill : loc) x y z (Φ : iProp Σ) :=
    (WP Call (Val create) [Val (i2v 2 ssize_t)] {{ r, ⌜r = val_of_loc (ptr x)⌝ ∗
      WP call_three fill (ptr x) (i2v 1 ssize_t) (ptr z) {{ u, ⌜u = i2v 0 i32⌝ ∗
        WP call_three fill (ptr x) (i2v 0 ssize_t) (ptr y) {{ v, ⌜v = i2v 0 i32⌝ ∗ Φ }} }} }})%I.

  Definition pair_entries create fill e a s make set :=
    (fntbl_entry create (impl_client_tuple_new make) ∗ tuple_new_entries e a make ∗
     fntbl_entry fill (impl_client_tuple_fill set) ∗ tuple_fill_entries s set)%I.

  (* Fill slot 1 before slot 0. The intermediate tuple still has a
     hole and cannot be published. The input roots need not be distinct. *)
  Theorem wp_cached_pair create fill cache e a s make set x y z w flags (Φ : iProp Σ) :
    feature flags (1 ≪ 26) = true ->
    pair_entries create fill e a s make set -∗ hit cache e a w 2 x -∗
    type_flags (ptr cls) flags -∗ root γ y -∗ root γ z -∗ runtime w None -∗
    (⌜new_tuple_at effects w x ∧ ¬ resident x⌝ -∗ type_flags (ptr cls) flags -∗
      row x [y;z] -∗ root γ x -∗ runtime (copied effects w TuplePayload x [y;z]) None -∗ Φ) -∗
    pair_program create fill x y z Φ.
  Proof.
    iIntros (Hflag) "(Hnew & Hmake & #Hfill & #Hset) Hhit Hflags Hy Hz Hw HΦ".
    iPoseProof (wp_client_tuple_new_cache token γ η ptr outside resident effects env track d
      t interp error_class mt create cache e a make w (i2v 2 ssize_t) 2 x eq_refl
      with "Hnew Hmake Hhit Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hb & Hw)".
    destruct Hv as [-> [Hfresh Hnr]]. iSplit; first done.
    iPoseProof (wp_client_tuple_fill γ ptr outside effects fill s set x [None;None]
      (i2v 1 ssize_t) 1 z flags eq_refl eq_refl Hflag with "Hfill Hset Hflags Hb Hz") as "Hone".
    iApply (wp_wand with "Hone"). iIntros (r) "($ & Hflags & Hb)".
    iPoseProof (wp_client_tuple_fill γ ptr outside effects fill s set x [None;Some z]
      (i2v 0 ssize_t) 0 y flags eq_refl eq_refl Hflag with "Hfill Hset Hflags Hb Hy") as "Hzero".
    iApply wp_fupd. iApply (wp_wand with "Hzero"). iIntros (u) "(-> & Hflags & Hb)".
    iMod (publish_private_tuple token γ η ptr outside resident heap effects w x [y;z]
      Hfresh with "Hb Hw") as "(Hrow & Hroot & Hw)".
    iModIntro. iSplit; first done. by iApply ("HΦ" with "[] Hflags Hrow Hroot Hw").
  Qed.

  Local Notation observe := (tuple_observe token γ η ptr outside resident heap effects).

  Theorem wp_cached_pair_observe create fill cache e a s make set x y z w flags inspect drop iv i item :
    feature flags (1 ≪ 26) = true -> val_to_Z iv ssize_t = Some i -> at_index [y;z] i = Some item ->
    pair_entries create fill e a s make set -∗ hit cache e a w 2 x -∗
    inspection_code inspect -∗ tuple_drop drop -∗ type_flags (ptr cls) flags -∗
    root γ y -∗ root γ z -∗ runtime w None -∗
    pair_program create fill x y z
      (observe inspect drop x [y;z] flags iv item (copied effects w TuplePayload x [y;z])).
  Proof.
    iIntros (Hflags Hi Hhit) "Hcode Hhit Hinspect Hdrop Hflags Hy Hz Hw".
    iApply (wp_cached_pair create fill cache e a s make set x y z w flags _ Hflags
      with "Hcode Hhit Hflags Hy Hz Hw").
    iIntros "%Hfresh Hflags Hrow Hroot Hw". destruct Hfresh as [_ Hnr].
    by iApply (wp_tuple_observe token γ η ptr outside resident heap effects
      inspect drop x [y;z] flags iv i item _ Hi Hhit Hflags Hnr
      with "Hinspect Hdrop Hflags Hrow Hroot Hw").
  Qed.

  Theorem wp_cached_singleton_observe client cache e a s make set retain x y w flags inspect drop :
    feature flags (1 ≪ 26) = true ->
    singleton_entries client e a s make set retain -∗ hit cache e a w 1 x -∗
    inspection_code inspect -∗ tuple_drop drop -∗ type_flags (ptr cls) flags -∗
    live_argument (list_handle γ ptr resident) (ptr y) (Some y) -∗ runtime w None -∗
    WP call_ptr client (ptr y) {{ v, ⌜v = val_of_loc (ptr x)⌝ ∗
      live_argument (list_handle γ ptr resident) (ptr y) (Some y) ∗
      observe inspect drop x [y] flags (i2v 0 ssize_t) y (copied effects w TuplePayload x [y]) }}.
  Proof.
    iIntros (Hflags) "Hcode Hhit Hinspect Hdrop Hflags Hy Hw".
    iPoseProof (wp_client_tuple_one_cache token γ η ptr outside resident effects env track d
      t interp error_class mt client cache e a s make set retain y flags w x Hflags
      with "Hcode Hhit Hflags Hy Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hflags & $ & Hrow & Hroot & Hw)".
    destruct Hv as [-> [_ Hnr]]. iSplit; first done.
    by iApply (wp_tuple_observe token γ η ptr outside resident heap effects
      inspect drop x [y] flags (i2v 0 ssize_t) 0 y _ eq_refl eq_refl Hflags Hnr
      with "Hinspect Hdrop Hflags Hrow Hroot Hw").
  Qed.
End Pair.
