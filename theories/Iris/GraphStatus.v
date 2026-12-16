From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup OptionalStatus.
From SnakeEyes.Iris Require Import Contract Ownership Loan Realization OptionalStatus
  GraphHandles GraphIndicator CountedGraph CountedProbe.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.

  Definition graph_status :=
    classifier present_test present_test (graph_drop γ) (graph_occurred γ ρ).

  Theorem realize_status : realizable graph_status.
  Proof. apply realize_classifier; [apply realize_drop|apply realize_occurred]. Qed.

  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation state := (counted_state γ ρ heap extra).
  Local Notation keep := (λ _ : Id, λ w after : W, after = w).
  Local Notation result := (api_result (option Id) Id).

  Definition account rs w obj := state w (with_indicator rs obj).

  Lemma graph_service rs (out : result) :
    ⊢ service present_test (graph_drop γ) (graph_occurred γ ρ) (account rs)
      (@eq (option Id)) (graph_handle γ) keep out.
  Proof.
    destruct out as [[x|]|e]; [|apply counted_test|apply counted_test].
    iIntros (v w) "Hv Hw".
    iDestruct (reference_exact γ (Some x) v with "Hv") as "[-> Hx]".
    iApply (counted_drop γ ρ heap extra w rs None x _ with "Hx Hw").
    iIntros "Hw". iExists w. by iFrame.
  Qed.

  (* The graph profile defers collection. An acquired result is
     debited exactly once. The null path reads the indicator and
     its class, leaving any pending root in place. *)
  Theorem run_status w rs (out : result) v :
    graph_reference γ (encode_result id None out).1 v -∗
    state w (with_return id rs out) (pending out) -∗
    run graph_status v (λ z, ⌜z = optional_status out⌝ ∗ state w rs (pending out))%I.
  Proof.
    iIntros "Hv Hw".
    iPoseProof (run_classifier present_test present_test (graph_drop γ) (graph_occurred γ ρ)
      (account rs) (@eq (option Id)) (graph_handle γ) keep w out v
      with "[] [] Hv [Hw]") as "H".
    - iApply test_reference.
    - iApply graph_service.
    - by destruct out.
    - iApply (run_wand with "H"). iIntros (z) "[$ H]".
      iDestruct "H" as (after Hafter) "Hw". apply preserve_result in Hafter. by subst after.
  Qed.
End Graph.
