From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Integral Boxing.
From SnakeEyes.Iris Require Import Contract Publication Ownership RootList Size Methods
  Effects Boxing.
From SnakeEyes.Palladium Require Import Language Execution Binding Expression
  ExpressionEffects ExpressionOwnership ExpressionBoundary.

(* MeasureLength uses the existing scalar contract, including its
   original bound. MakeInteger gets a separate operation entry. This
   keeps the two side effects and the pending exception visible at the
   intermediate world, even if constructing the integer fails. *)
Section Boxing.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation policy := (private_roots extra).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation supports := (supports_expression γ heap policy).
  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.
  Local Notation scalar := (length_value (scalar_bound api)).
  Local Notation size := (raw_length api).
  Local Notation make := (box_length (max := scalar_bound api) ints).
  Local Notation runtime δ := (physical δ core).

  Definition scalar_contract :=
    ∀ δ, ⊢ unary_spec (runtime δ) (logical_handle hold) size (transition_binding δ size).
  Definition constructor_contract :=
    ∀ δ, ⊢ box_spec ints (runtime δ) hold (operation_entry make δ).

  Lemma scalar_loan (r : api_result scalar Id) held after :
    core after (pending r) -∗ list_roots γ held -∗
    protected_frame γ heap policy
      (result_roots (tagged_exit (λ n, ScalarValue (length_Z n)) r) ++ held) after (pending r).
  Proof.
    iIntros "[H Hextra] Hheld". iDestruct "H" as (rs) "[Hs Herr]".
    iApply (recover_ledger with "Hs Hextra").
    destruct r as [n|e]; first done. by rewrite /= list_roots_cons; iFrame.
  Qed.

  (* On success the result is an unowned number. On error the
     pending root is transferred in addition to the receiver loan. *)
  Theorem scalar_support x held w :
    scalar_contract ->
    ⊢ supports (x :: held) w (measure_effect api (ObjectValue x)).
  Proof.
    intros Hspec. rewrite /supports_expression expose_ledger list_roots_cons.
    iIntros "[Hcore [Hx Hrest]]".
    iMod (ghost_var_alloc (w,(None : option Id))) as (δ) "[Ht Hu]".
    iPoseProof (Hspec δ) as "#Hspec".
    iDestruct ("Hspec" $! x x w with "[$Hx //] [$Hu $Hcore]")
      as (initial) "(Hu & %Henabled & Hrun)".
    iDestruct (ghost_var_agree with "Ht Hu") as %[= <-].
    iModIntro. iSplit.
    - iPureIntro. destruct Henabled as (out & after & Hstep).
      exists (tagged_exit (λ n, ScalarValue (length_Z n)) out), after.
      apply lift_value_exact. by exists out.
    - iIntros (r after Hr).
      apply lift_value_exact in Hr as (out & Ha & ->).
      iMod (ghost_var_update_halves (after,pending out) with "Ht Hu") as "[Ht Hu]".
      iMod ("Hrun" $! out after with "[//] Hu") as "H".
      iDestruct "H" as (actual _) "([_ Hx] & Hu & Hcore)".
      iDestruct (ghost_var_agree with "Ht Hu") as %[= <-].
      iModIntro. destruct out as [n|e];
        iApply (scalar_loan _ _ _ with "Hcore [Hx Hrest]"); by rewrite list_roots_cons; iFrame.
  Qed.

  Theorem constructor_support (n : scalar) held w :
    wrap_integer api = box_integer ints ->
    constructor_contract ->
    ⊢ supports held w (wrap_effect api (ScalarValue (length_Z n))).
  Proof.
    intros Hwrap Hspec. rewrite /wrap_effect Hwrap.
    apply (support_from_entry γ heap extra scalar make [] held n w).
    iIntros (δ) "_ Hw". iPoseProof (Hspec δ) as "#Hbox".
    iApply (run_wand with "(Hbox Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hr Hw]".
    iExists after. rewrite /list_roots big_sepL_nil. by iFrame.
  Qed.
End Boxing.
