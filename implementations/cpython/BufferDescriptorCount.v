From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import BufferStorage BufferAddressCount.
Require SnakeEyes.CPython.Identity.

Local Open Scope Z_scope.

Section Descriptor.
  Context `{!refinedcG Σ} {A : Type}.
  Implicit Types (table : gmap loc A).

  (* A ticket is keyed by the address of the Py_buffer. The registry
     retains the five words the bytearray release hook leaves untouched.
     This accounts for live descriptors independently of client code. *)
  Definition view_registry table :=
    ([∗ map] p ↦ _ ∈ table, loc_in_bounds p 80 ∗ view_suffix p)%I.

  Lemma occupied_suffix p :
    view_suffix p -∗ Identity.occupied (view_marker p).
  Proof.
    have Hlt := view_offset_lt p.
    rewrite /view_suffix (split_block _ 40 (view_offset p) ltac:(lia)).
    iIntros "[_ Htail]".
    iDestruct "Htail" as (v Hv) "Hv".
    destruct v as [|b v]; first simpl in Hv; first lia.
    iExists b. change (b :: v) with ([b] ++ v)%list.
    rewrite heap_mapsto_app. by iDestruct "Hv" as "[$ _]".
  Qed.

  Lemma fresh_descriptor table p :
    view_registry table -∗ view_suffix p -∗ ⌜table !! p = None⌝.
  Proof.
    destruct (table !! p) as [v|] eqn:Hp; last by iIntros.
    rewrite /view_registry (big_sepM_delete _ table p v Hp).
    iIntros "[[_ Hs] _] Ht".
    iPoseProof (occupied_suffix with "Hs") as "Hs".
    iPoseProof (occupied_suffix with "Ht") as "Ht".
    iDestruct (Identity.occupied_separate with "Hs Ht") as %Hne.
    done.
  Qed.

  Lemma registry_count table :
    view_registry table -∗ ⌜0 ≤ Z.of_nat (size table) < max_int i64⌝.
  Proof.
    iIntros "Htable".
    iAssert ⌜∀ p, is_Some (table !! p) -> 0 ≤ view_index p < 2^62⌝%I as %Hrange.
    { rewrite bi.pure_forall. iIntros (p). rewrite bi.pure_impl.
      iIntros ([v Hp]).
      iDestruct (big_sepM_lookup _ _ _ _ Hp with "Htable") as "[#Hb _]".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %Hb.
      iPureIntro. by apply view_index_range. }
    iAssert ⌜∀ p q, is_Some (table !! p) -> is_Some (table !! q) ->
      view_index p = view_index q -> p = q⌝%I as %Hinj.
    { rewrite bi.pure_forall. iIntros (p). rewrite bi.pure_forall. iIntros (q).
      rewrite !bi.pure_impl. iIntros ([u Hp] [v Hq] Heq). destruct (decide (p = q)) as [->|Hne]; first done.
      iEval (rewrite /view_registry (big_sepM_delete _ table p u Hp)) in "Htable".
      iDestruct "Htable" as "[[_ Hs] Hrest]".
      rewrite -(lookup_delete_ne table p q Hne) in Hq.
      iDestruct (big_sepM_lookup _ _ _ _ Hq with "Hrest") as "[_ Ht]".
      iPoseProof (occupied_suffix with "Hs") as "Hs".
      iPoseProof (occupied_suffix with "Ht") as "Ht".
      iDestruct (Identity.occupied_separate with "Hs Ht") as %Hd.
      by rewrite !view_marker_address Heq in Hd. }
    iPureIntro. by apply view_count_bound.
  Qed.
End Descriptor.
