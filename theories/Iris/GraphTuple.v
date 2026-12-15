From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed TupleView GraphTuple.
From SnakeEyes.Iris Require Import Contract Reference Ownership Array ArrayAcquire OptionalObject Loan
  GraphRead GraphHandles GraphIndicator Realization.

(* This implementation uses the graph itself as its world. One reserved
   exception instance stays rooted throughout. Installing it acquires a
   second, independent root for the current indicator. *)
Section Tuple.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable exc : Id.
  Definition reserve (_ : object_heap Id) := root γ exc.
  Definition tuple_runtime := indicator_runtime γ η id reserve.
  Local Notation rest := (indicator_state η reserve).
  Local Notation handle := (graph_handle γ).
  Local Notation same := (@eq (option Id)).
  Local Notation address := (λ _ : object_heap Id, @id Id).

  Lemma reserved_live h err : tuple_runtime h err -∗ ⌜live h exc⌝.
  Proof.
    iIntros "[Hg [_ Hx]]". iDestruct "Hg" as (rs) "[Hs _]".
    by iApply (root_live with "Hs Hx").
  Qed.

  Definition checked_item : binding Σ (option Id) (option Id).
  Proof.
    refine {| run := λ v Φ, match v with
      | Some y => Φ (Some y)
      | None => run (graph_raise γ η) (Some exc) (λ _, Φ None)
      end |}.
    iIntros ([y|] Φ Ψ) "H Hk"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_checked_item : realizable checked_item.
  Proof.
    iIntros ([y|] Φ) "H"; first by iExists (Some y).
    iMod (realize_raise γ η (Some exc) _ with "H") as (u) "H". by iExists None.
  Qed.

  Definition tuple_borrow := loan_binding (graph_read γ tuple_probe) checked_item.
  Definition tuple_acquire := acquire tuple_borrow (graph_pin γ).

  Lemma realize_tuple_borrow : realizable tuple_borrow.
  Proof. apply realize_loan; [apply realize_read|apply realize_checked_item]. Qed.

  Lemma realize_tuple_acquire : realizable tuple_acquire.
  Proof. apply realize_acquire; [apply realize_tuple_borrow|apply realize_pin]. Qed.

  Lemma checked_item_spec h x xs n :
    read_tuple h x = Some xs -> tuple_runtime h None -∗
    run checked_item (at_index xs n) (λ v,
      ⌜current_borrow same live address h (at_index xs n) v⌝ ∗
      tuple_runtime h (pending_error (tuple_answer exc (at_index xs n))))%I.
  Proof.
    iIntros (Hxs) "Hw". destruct (at_index xs n) as [y|] eqn:Hy.
    - iDestruct (current_closed γ id rest with "Hw") as %Hclosed.
      iFrame. iPureIntro. split; last done. exact (tuple_hit_live h x xs n y Hclosed Hxs Hy).
    - iDestruct (reserved_live with "Hw") as %He.
      iPoseProof (graph_raise_spec γ η id reserve h None exc He with "Hw") as "H".
      iApply (run_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  Lemma tuple_borrow_spec :
    ⊢ read_spec (tuple_arrays exc) tuple_runtime handle handle (@eq Z) same
      live address TuplePayload false tuple_borrow.
  Proof.
    iIntros "!>" (p i xs x h n -> Hxs) "[-> Hx] Hw".
    change (read_tuple h x = Some xs) in Hxs.
    iApply (read_current_graph γ id rest tuple_probe _ _ _ _ _
      (tuple_probe_at h x xs n Hxs) with "Hw").
    iIntros "Hw". iPoseProof (checked_item_spec h x xs n Hxs with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[%Hv Hw]".
    iSplitL "Hx"; first by iFrame. iExists (tuple_answer exc (at_index xs n)), h.
    iFrame "Hw". iSplit; first by iPureIntro; apply tuple_read_exact.
    by destruct (at_index xs n).
  Qed.

  Lemma tuple_promote_spec :
    ⊢ promote_spec tuple_runtime same handle live address (graph_pin γ).
  Proof. exact (graph_promote_spec γ id rest). Qed.

  (* An absent result passes through promotion untouched, including
     the exception raised by the failed read. *)
  Lemma tuple_acquire_spec :
    ⊢ read_spec (tuple_arrays exc) tuple_runtime handle handle (@eq Z) same
      live address TuplePayload true tuple_acquire.
  Proof.
    iApply (acquire_read_spec (tuple_arrays exc) tuple_runtime handle (root γ)
      (@eq Z) live TuplePayload tuple_borrow (graph_pin γ) with "[] []").
    - iApply tuple_borrow_spec.
    - iApply tuple_promote_spec.
  Qed.

  Lemma run_tuple_owned x h xs n :
    read_tuple h x = Some xs -> handle x x -∗ tuple_runtime h None -∗
    run tuple_acquire (x,n) (λ v, handle x x ∗
      owned_post tuple_runtime same handle (array_read (tuple_arrays exc) xs h n) v)%I.
  Proof.
    iIntros (Hxs) "Hx Hw".
    iApply (run_promote (tuple_arrays exc) tuple_runtime handle handle (@eq Z) same
      live address TuplePayload tuple_borrow (graph_pin γ) x n xs x h n eq_refl Hxs
      with "[] [] Hx Hw"); [iApply tuple_borrow_spec|iApply tuple_promote_spec].
  Qed.
End Tuple.
