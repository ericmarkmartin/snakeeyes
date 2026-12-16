From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import Increment Retain.

Local Open Scope Z_scope.

(* The GIL build tests the sign bit of the low word for immortality.
   An increment can enter this region even before the all-ones value
   that suppresses further stores. *)
Definition immortal_threshold : Z := 2147483648.

Definition count_matches (refs : nat) (n : Z) :=
  0 < n <= max_int u32 /\
  (n = Z.of_nat refs \/
   (immortal_threshold <= n /\ Z.min (Z.of_nat refs) (max_int u32) <= n)).

Lemma count_increment refs n :
  count_matches refs n -> count_matches (S refs) (incremented n).
Proof.
  rewrite /count_matches /incremented /immortal_threshold Nat2Z.inj_succ.
  change (max_int u32) with 4294967295. lia.
Qed.

Lemma mortal_exact refs n :
  count_matches refs n -> n < immortal_threshold -> n = Z.of_nat refs.
Proof. rewrite /count_matches. lia. Qed.

Lemma immortal_sticky refs n :
  count_matches (S refs) n -> immortal_threshold <= n -> count_matches refs n.
Proof. rewrite /count_matches Nat2Z.inj_succ. lia. Qed.

Lemma saturation_sticky refs :
  count_matches refs (max_int u32) /\ incremented (max_int u32) = max_int u32.
Proof.
  rewrite /count_matches /incremented /immortal_threshold.
  change (max_int u32) with 4294967295. lia.
Qed.

Section Graph.
  Context `{Countable Id}.
  Implicit Types (x y : Id) (h : object_heap Id) (d : object_record Id).

  Definition record_edges d : list Id :=
    class_id d :: (map_to_list (attributes d)).*2 ++ extra_edges d ++
      match kind d with
      | Ordinary => []
      | TupleItems items => items
      | ClassBases bases => bases
      end.

  Lemma record_edges_spec d y :
    y ∈ record_edges d <-> strong_edge d y.
  Proof.
    have Hattrs : y ∈ (map_to_list (attributes d)).*2 <->
        ∃ key, attributes d !! key = Some y.
    { rewrite list_elem_of_fmap. split.
      - intros [[key x] [-> Hin]]. exists key. by apply elem_of_map_to_list.
      - intros [key Hkey]. exists (key, y). split; first done. by apply elem_of_map_to_list. }
    rewrite /record_edges elem_of_cons !elem_of_app Hattrs /strong_edge /class_edge.
    destruct (kind d); try rewrite elem_of_nil; naive_solver.
  Qed.

  (* Retain each occurrence, including repeated tuple elements, two
     attributes pointing to the same object, and self-edges. *)
  Definition graph_incoming h : gmultiset Id :=
    list_to_set_disj (map_to_list h ≫= λ entry,
      if entry.2 is Some d then record_edges d else []).

  Lemma graph_incoming_spec h y :
    y ∈ graph_incoming h <-> ∃ x d, object_at h x d /\ strong_edge d y.
  Proof.
    rewrite /object_at /graph_incoming elem_of_list_to_set_disj list_elem_of_bind.
    split.
    - intros [[x [d|]] [Hedge Hin]]; last by apply elem_of_nil in Hedge.
      exists x, d. split; first exact (proj1 (elem_of_map_to_list (M:=gmap Id) h x (Some d)) Hin).
      by apply record_edges_spec.
    - intros (x & d & Hx & Hedge). exists (x, Some d).
      split; first by apply record_edges_spec.
      exact (proj2 (elem_of_map_to_list (M:=gmap Id) h x (Some d)) Hx).
  Qed.
End Graph.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Implicit Types (x y : Id) (h : object_heap Id) (roots : gmultiset Id).

  (* The graph and any other runtime references are counted independently
     of logical roots held by clients. Neither changes during a retain. *)
  Definition external_count h x : nat :=
    outside h x + multiplicity x (graph_incoming h).

  Definition count_cell h roots x (entry : option (object_record Id)) : iProp Σ :=
    match entry with
    | None => emp
    | Some _ =>
        ∃ n, ⌜count_matches (external_count h x + multiplicity x roots)%nat n⌝ ∗ low_count (ptr x) n
    end%I.

  Definition physical_counts h roots : iProp Σ :=
    ([∗ map] x ↦ entry ∈ h, count_cell h roots x entry)%I.

  Definition counted_runtime h err : iProp Σ :=
    (∃ roots, object_store γ h roots ∗ physical_counts h roots ∗ rest h err)%I.

  Definition counted_receiver p x : iProp Σ :=
    (⌜p = ptr x⌝ ∗ ∃ q d, object_fact γ x q d)%I.

  Definition counted_owned p x : iProp Σ :=
    (⌜p = ptr x⌝ ∗ root γ x)%I.

  (* An isolated object can have its count word held by another rule.
     The remaining words still count edges in the entire graph. *)
  Lemma expose_count_in (index : object_heap Id) h roots x :
    live index x -> ([∗ map] y ↦ v ∈ index, count_cell h roots y v) -∗
    ∃ n, ⌜0 < n⌝ ∗ low_count (ptr x) n ∗
      (low_count (ptr x) (incremented n) -∗
        [∗ map] y ↦ v ∈ index, count_cell h (roots ⊎ {[+ x +]}) y v).
  Proof.
    intros [d Hx]. rewrite (big_sepM_delete _ index x (Some d) Hx).
    iIntros "[Hcell Hrest]". iDestruct "Hcell" as (n Hmatch) "Hword".
    iExists n. iFrame "Hword". iSplit; first by iPureIntro; destruct Hmatch as [[? ?] _].
    iIntros "Hword". rewrite (big_sepM_delete _ index x (Some d) Hx). iSplitL "Hword".
    - iExists (incremented n). iFrame. iPureIntro.
      rewrite multiplicity_disj_union multiplicity_singleton_eq.
      rewrite !Nat.add_1_r Nat.add_succ_r. by apply count_increment.
    - iApply (big_sepM_mono with "Hrest").
      intros y entry Hy. apply lookup_delete_Some in Hy as [Hne _].
      rewrite /count_cell multiplicity_disj_union multiplicity_singleton_ne; last congruence.
      by rewrite Nat.add_0_r.
  Qed.

  Lemma expose_count h roots x :
    live h x -> physical_counts h roots -∗
    ∃ n, ⌜0 < n⌝ ∗ low_count (ptr x) n ∗
      (low_count (ptr x) (incremented n) -∗ physical_counts h (roots ⊎ {[+ x +]})).
  Proof. apply expose_count_in. Qed.

  Lemma retain_live h x err :
    live h x -> counted_runtime h err -∗
    can_retain (ptr x) (counted_owned (ptr x) x ∗ counted_runtime h err).
  Proof.
    intros Hlive. iDestruct 1 as (roots) "(Hstore & Hcounts & Hrest)".
    iDestruct (expose_count _ _ _ Hlive with "Hcounts") as (n Hpos) "[Hword Hclose]".
    iExists n. iFrame "Hword". iSplit; first done. iIntros "Hword".
    iMod (root_acquire _ _ _ _ Hlive with "Hstore") as "[Hstore Hroot]". iModIntro.
    iSplitL "Hroot"; first by iFrame.
    iExists (roots ⊎ {[+ x +]}). iFrame "Hstore Hrest". by iApply "Hclose".
  Qed.

  Lemma counted_arguments :
    ⊢ argument_counts counted_runtime counted_receiver counted_owned.
  Proof.
    iIntros "!>" (p x h err Hnz) "[-> Hfact] Hw". iDestruct "Hfact" as (q d) "Hfact".
    iAssert (⌜live h x⌝)%I as %Hlive.
    { iDestruct "Hw" as (roots) "[Hstore _]".
      iDestruct (object_lookup with "Hstore Hfact") as %Hx. by iExists d. }
    iPoseProof (retain_live h x err Hlive with "Hw") as "Hcount".
    iApply (can_retain_mono with "Hcount"). iIntros "$".
    iSplit; first done. by iExists q, d.
  Qed.

  Lemma counted_borrows :
    ⊢ borrowed_counts counted_runtime counted_owned live (λ _ x, ptr x).
  Proof.
    iIntros "!>" (h x err Hlive Hnz) "Hw". by iApply (retain_live with "Hw").
  Qed.
End Counts.
