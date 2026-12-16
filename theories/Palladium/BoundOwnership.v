From Stdlib Require Import Lia.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Methods Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Methods Collection Tracing MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary FrameTrace SavedGlobalModel BoundGraph BoundDescriptor BoundProgram.

Section Allocation.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.

  (* Temporary references acquired while binding move into a fresh
     graph record. The ledger gains exactly the owned wrapper, even
     for an object that is both the receiver and the function. *)
  Lemma trace_method_allocation h rs obj cls fn x :
    h !! obj = None -> is_class h cls -> live h fn -> live h x ->
    tracing_state γ h rs ==∗
      tracing_state γ (<[obj := Some (method_record cls fn x)]> h) (rs ⊎ {[+ obj +]}) ∗
      root γ obj.
  Proof.
    iIntros (Hfresh Hclass Hf Hx) "[Hs Hfacts]".
    iMod (root_target _ _ _ (Target fn (Some x)) (conj Hf Hx) with "Hs") as "[Hs Ht]".
    iMod (materialize_method _ _ _ cls obj fn x Hfresh Hclass with "Hs Ht")
      as "(Hs & Hobj & Hd & _)".
    have Hcount : add_target rs (Target fn (Some x)) ∖ {[+ fn +]} ∖ {[+ x +]} = rs.
    { unfold add_target. cbn [leading_argument method_function]. multiset_solver. }
    iEval (rewrite Hcount) in "Hs".
    iModIntro. iFrame "Hs Hobj".
    have Hunused : records h !! obj = None by rewrite /records lookup_omap Hfresh.
    rewrite /group_facts /records omap_insert /= big_sepM_insert; [by iFrame|done].
  Qed.
End Allocation.

Section Operations.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition method_extra := frame_facts γ method_heap (λ _ _, list_roots γ method_codes).
  Local Notation policy := (private_roots method_extra).

  Lemma bind_method_support held w :
    ⊢ supports_expression γ method_heap policy held w
      (attribute_effect actual_method (ObjectValue 2) (ObjectValue 12)).
  Proof.
    iApply (supports_exact _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (bind_target_at w))).
    iIntros "[H Hheld]". iDestruct "H" as (outside) "[Hs [Hfacts Hcodes]]".
    have Hclass : is_class (method_heap w) 0.
    { exists global_meta, []. split; last done. rewrite /object_at prior_entries; [done|lia]. }
    have Hfn : live (method_heap w) (selected_target w.1).
    { destruct w as [[] history]; [exists (global_plain [6])|exists (global_plain [6])|
        exists (global_plain [])]; cbn [fst selected_target];
        rewrite /object_at prior_entries; [done|lia|done|lia|done|lia]. }
    have Hx : live (method_heap w) 2.
    { exists global_receiver. rewrite /object_at prior_entries; [done|lia]. }
    iMod (trace_method_allocation _ _ _ _ _ _ _ (unallocated_method w _ (Nat.le_refl _))
      Hclass Hfn Hx with "[Hs Hfacts]") as "[[Hs Hfacts] Hmethod]"; first by iFrame.
    iModIntro. iApply (recover_ledger γ method_heap method_extra (fresh_wrapper w.2 :: held)
      (allocate_wrapper w) None _ with "Hs [Hfacts Hcodes] [Hmethod Hheld]").
    - by iFrame.
    - rewrite list_roots_cons. by iFrame.
  Qed.

  (* Updating the class does not consume the saved callable in the
     suspended caller. The new class is visible on both exits. *)
  Lemma edit_method_support held w :
    ⊢ supports_expression γ method_heap policy held w
      (attribute_effect actual_method (ObjectValue 2) (ObjectValue 13)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (replace_target_at w))).
    - destruct w as [[] history]; constructor; try done;
        [exists global_receiver|exists (global_plain [])|exists global_receiver];
        rewrite /object_at prior_entries; try done; lia.
    - iIntros (rs) "Hs $".
      have Htable : object_at (method_heap w) 1 (method_class w.1).
      { rewrite /object_at prior_entries; [done|lia]. }
      have Hnew : live (method_heap w) 8.
      { exists (global_plain []). rewrite /object_at prior_entries; [done|lia]. }
      iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Hnew with "Hs") as "Hs".
      by rewrite method_change.
  Qed.
End Operations.
