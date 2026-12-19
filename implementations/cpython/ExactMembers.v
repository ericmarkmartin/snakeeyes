From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects LastRoot RootDrain.
From SnakeEyes.Iris Require Import Ownership Collection Tracing RootList CountedGraph
  CountedTransition RegisteredHeap QuietPrefix.
Require SnakeEyes.Iris.RegisteredRetire.
From SnakeEyes.CPython Require Import ReferenceCounts ListCounts LeafCounts
  ExactCounts ExactCountTransfer ExactRoots.

Section Members.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id)
    (x : Id) (d : object_record Id) (xs : list Id).

  (* Detaching fields keeps each outgoing occurrence, including
     aliases. The only edge lost here is to a fixed static class. *)
  Lemma member_balance h rs x d xs :
    object_at h x d -> record_edges d = class_id d :: xs ->
    static_balance h rs x (class_id d) (pinned rs xs).
  Proof.
    intros Hx Hmembers.
    rewrite /static_balance (incoming_existing _ _ _ Hx) incoming_retirement
      Hmembers list_to_set_disj_cons /pinned. multiset_solver.
  Qed.

  Lemma members_survive h rs x d xs :
    object_at h x d -> record_edges d = class_id d :: xs ->
    last_root h rs x = true -> heap_closed h ->
    Forall (live (<[x := None]> h)) xs.
  Proof.
    intros Hx Hmembers Hlast Hclosed. apply Forall_forall. intros y Hy.
    have Hedge : strong_edge d y by rewrite -record_edges_spec Hmembers elem_of_cons; right.
    have Hne : x ≠ y.
    { intros ->. apply last_root_exact in Hlast as [_ Hno]. by eapply Hno. }
    destruct (proj1 (Hclosed _ _ Hx) _ Hedge) as [dy Hdy].
    exists dy. by rewrite /object_at lookup_insert_ne.
  Qed.

  Context {W : Type} `{!refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation others := (exact_others outside fixed ptr).
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).

  (* Enter after giving up the temporary root. Even with a pending
     exception, none of the newly pinned members is the dying object. *)
  Theorem retire_members h (w : W) rs err x d xs :
    object_at h x d -> record_edges d = class_id d :: xs ->
    fixed (class_id d) = true -> last_root h (with_indicator rs err) x = true ->
    whole γ η h w rs err -∗ others h (with_indicator rs err) x ==∗
      retired γ x ∗ list_roots γ xs ∗ current (<[x := None]> h) w (pinned rs xs) err.
  Proof.
    iIntros (Hx Hmembers Hfixed Hlast) "Hw Hothers".
    iAssert (⌜heap_closed h⌝)%I as %Hclosed.
    { iDestruct "Hw" as "[_ [Hs _]]". by iDestruct (trace_valid with "Hs") as %[]. }
    iMod (RegisteredRetire.retire _ _ _ _ _ _ _ _ Hx Hlast with "Hw")
      as "[(Hfacts & Hs & Hv & He) $]".
    iMod (acquire_list_roots _ _ _ _ (members_survive _ _ _ _ _ Hx Hmembers Hlast Hclosed)
      with "Hs") as "[Hs $]".
    iModIntro. rewrite /exact_state /whole /counted -pins_indicator.
    iFrame "Hs Hfacts Hv He".
    by iApply (exact_retire _ _ _ _ _ _ _ _ Hfixed
      (member_balance _ _ _ _ _ Hx Hmembers) with "Hothers").
  Qed.
End Members.
