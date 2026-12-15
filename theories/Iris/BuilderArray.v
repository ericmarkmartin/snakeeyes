From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage
  BuilderProfile GraphTuple BuilderArray.
From SnakeEyes.Iris Require Import Contract Reference Ownership Array OptionalObject ArrayAcquire
  GraphRead GraphHandles GraphIndicator GraphTuple BuilderState StorageRead Loan Realization.

Section Access.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation exc := (array_fault policy OutOfBounds).
  Local Notation view := (arrays (builder_model policy)).
  Local Notation state := (builder_runtime policy γ η ρ).
  Local Notation handle := (graph_handle γ).
  Local Notation same := (@eq (option Id)).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ _ : sequence_world Id, @id Id).
  Local Notation read := (read_spec view state handle handle (@eq Z) same alive address).

  (* Lists use the payload table. Complete tuples share the projection
     and executable read bindings of the bare object graph. *)
  Definition builder_probe family : binding Σ (Id * Z) (option Id) :=
    match family with
    | ListPayload => storage_read state (storage_probe ListPayload)
    | TuplePayload => graph_read γ tuple_probe
    end.

  Definition builder_borrow family := loan_binding (builder_probe family) (checked_item γ ρ exc).
  Definition builder_read family := acquire (builder_borrow family) (graph_pin γ).

  Lemma reuse_tuple_read : builder_read TuplePayload = tuple_acquire γ ρ exc.
  Proof. done. Qed.

  Lemma realize_builder_borrow family : realizable (builder_borrow family).
  Proof.
    apply realize_loan; last apply realize_checked_item.
    destruct family; [apply realize_storage_read|apply realize_read].
  Qed.

  Lemma realize_builder_read family : realizable (builder_read family).
  Proof. apply realize_acquire; [apply realize_builder_borrow|apply realize_pin]. Qed.

  Lemma run_builder_probe family w x xs n (Φ : option Id -> iProp Σ) :
    contents view family w x = Some xs -> state w None -∗
    (state w None -∗ Φ (at_index xs n)) -∗ run (builder_probe family) (x,n) Φ.
  Proof.
    iIntros (Hxs) "Hw Hk". destruct family.
    - iApply (run_storage_read state (storage_probe ListPayload) _ _ _ _ _
        (storage_probe_at policy ListPayload w x xs n Hxs) with "Hw Hk").
    - iDestruct "Hw" as (rs) "((%Hc & Hs & Hm) & Hr)".
      have Htuple := ready_tuple_graph policy w x xs Hc Hxs.
      iApply (run_graph_read γ tuple_probe _ _ _ _ _ (tuple_probe_at _ _ _ n Htuple) with "Hs").
      iIntros "Hs". iApply "Hk". iExists rs. by iFrame.
  Qed.

  Lemma run_checked family w x xs n :
    contents view family w x = Some xs -> state w None -∗
    run (checked_item γ ρ exc) (at_index xs n) (λ v,
      ⌜current_borrow same alive address w (at_index xs n) v⌝ ∗
      state w (pending_error (tuple_answer exc (at_index xs n))))%I.
  Proof.
    iIntros (Hxs) "Hw". destruct (at_index xs n) as [y|] eqn:Hy.
    - iSplit; last done. iDestruct "Hw" as (rs) "((%Hc & Hs & _) & _)".
      iDestruct (store_closed with "Hs") as %Hclosed. iPureIntro.
      split; last done. by eapply storage_hit_live.
    - have He : exc ∈ reserve_ids policy.
      { rewrite /reserve_ids elem_of_app. right. by rewrite /= elem_of_cons; left. }
      iPoseProof (run_builder_error policy γ η ρ w exc He with "Hw") as "H".
      iApply (run_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  Lemma builder_borrow_spec family :
    ⊢ read family false (builder_borrow family).
  Proof.
    iIntros "!>" (p i xs x w n -> Hxs) "[-> Hx] Hw".
    iApply (run_builder_probe family w x xs n _ Hxs with "Hw"). iIntros "Hw".
    iPoseProof (run_checked family w x xs n Hxs with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[%Hv Hw]".
    iSplitL "Hx"; first by iFrame. iExists (tuple_answer exc (at_index xs n)), w.
    iFrame "Hw". iSplit; first by iPureIntro; apply storage_read_exact.
    by destruct (at_index xs n).
  Qed.

  Lemma builder_promote_spec :
    ⊢ promote_spec state same handle alive address (graph_pin γ).
  Proof.
    iIntros "!>" (v item w err Hb) "Hw".
    iEval (rewrite builder_graph) in "Hw".
    iPoseProof (graph_promote_spec γ sequence_heap
      (indicator_state ρ (sequence_extra policy γ η))) as "#Hpin".
    iPoseProof ("Hpin" $! v item w err with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[$ Hw]". by rewrite builder_graph.
  Qed.

  Lemma builder_read_spec family : ⊢ read family true (builder_read family).
  Proof.
    iApply (acquire_read_spec view state handle (root γ) (@eq Z) alive family
      (builder_borrow family) (graph_pin γ) with "[] []").
    - iApply builder_borrow_spec.
    - iApply builder_promote_spec.
  Qed.
End Access.
