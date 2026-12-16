From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferExports.
From SnakeEyes.CPython Require Import BufferDescriptorCount.

Local Open Scope Z_scope.

Section Counts.
  Context {B : Type} `{Countable Id}.
  Implicit Types (table next : gmap loc (export_view Id B)) (p : loc) (x y : Id).

  Definition provider_count table x :=
    Z.of_nat (size (filter (λ pv, exporter pv.2 = x) table)).

  Definition provider_update table x next n :=
    provider_count next x = n ∧
    ∀ y, y ≠ x -> provider_count next y = provider_count table y.

  Lemma provider_count_insert table p v :
    table !! p = None ->
    provider_update table (exporter v) (<[p:=v]> table)
      (provider_count table (exporter v) + 1).
  Proof.
    intros Hfresh. split.
    - rewrite /provider_count map_filter_insert_True; last done.
      rewrite map_size_insert_None; first lia. by apply map_lookup_filter_None; left.
    - intros y Hne. rewrite /provider_count map_filter_insert_False; last by simpl; congruence.
      by rewrite delete_id.
  Qed.

  Lemma provider_count_delete table p v :
    table !! p = Some v ->
    0 < provider_count table (exporter v) ∧
    provider_update table (exporter v) (delete p table)
      (provider_count table (exporter v) - 1).
  Proof.
    intros Hp.
    have Hfresh : delete p table !! p = None by apply lookup_delete_eq.
    have Hup := provider_count_insert (delete p table) p v Hfresh.
    rewrite (insert_delete_id _ _ _ Hp) in Hup. destruct Hup as [Hn He].
    split; [rewrite Hn /provider_count; lia|].
    split; [lia|]. intros y Hy. by rewrite (He _ Hy).
  Qed.

  Lemma provider_count_active table x : has_export table x ↔ 0 < provider_count table x.
  Proof.
    split.
    - intros (p & view & Hp & <-). by apply (provider_count_delete _ _ _ Hp).
    - rewrite /provider_count. set views := filter _ _. intros Hpos.
      destruct (decide (views = ∅)) as [Hempty|Hlive].
      { rewrite Hempty map_size_empty in Hpos. lia. }
      apply map_choose in Hlive as (p & v & Hv).
      apply map_lookup_filter_Some in Hv. by exists p, v.
  Qed.

  Context `{!refinedcG Σ}.

  Lemma provider_count_bound table x :
    view_registry table -∗ ⌜0 ≤ provider_count table x < max_int i64⌝.
  Proof.
    iIntros "Hreg". iApply registry_count.
    iApply (big_sepM_subseteq with "Hreg"). apply map_filter_subseteq.
  Qed.
End Counts.
