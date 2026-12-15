From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result VectorArguments Evaluation.
From SnakeEyes.Iris Require Import Contract Effects Evaluation.
From SnakeEyes.CAPI Require Import Unary Reference Exception Binding ObjectCall PointerArray.

Definition call_eval (api : loc) (arg : loc * loc * loc) :=
  Call (Val api) [Val arg.1.1; Val arg.1.2; Val arg.2].

Record extended_arguments := Extended {
  basic : loc * loc * loc;
  args : loc;
  nargs : val;
  kws : loc;
  nkws : val;
  defs : loc;
  ndefs : val;
  kwdefs : loc;
  closed : loc
}.

Definition extended_values arg : list val :=
  [val_of_loc (basic arg).1.1; val_of_loc (basic arg).1.2; val_of_loc (basic arg).2;
   val_of_loc (args arg); nargs arg; val_of_loc (kws arg); nkws arg;
   val_of_loc (defs arg); ndefs arg; val_of_loc (kwdefs arg); val_of_loc (closed arg)].

Definition call_extended (api : loc) arg := Call (Val api) (Val <$> extended_values arg).

Definition call_frame_ex (api : loc) (arg : loc * val) := Call (Val api) [Val arg.1; Val arg.2].

Section Evaluation.
  Context `{!refinedcG Σ}.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition input (arg : loc * loc * loc) (env : environment O) : iProp Σ :=
    (receiver arg.1.1 (compiled env) ∗ receiver arg.1.2 (global_dict env) ∗
      live_argument receiver arg.2 (local_map env))%I.

  (* These fractions protect the storage while callbacks can still
     change the objects denoted by the pointers. *)
  Definition array p (xs : list O) : iProp Σ :=
    (∃ q ps, pointer_array p q ps ∗
      [∗ list] h;x ∈ ps;xs, live_argument receiver h (Some x))%I.

  Lemma empty_array p : ⊢ array p [].
  Proof. iExists 1%Qp, []. rewrite pointer_array_nil big_sepL2_nil. by iFrame. Qed.

  Lemma array_bounds p xs :
    xs ≠ [] -> array p xs -∗ loc_in_bounds p (ly_size (void*) * length xs).
  Proof.
    iIntros (Hne) "H". iDestruct "H" as (q ps) "[Hps Hxs]".
    iDestruct (big_sepL2_length with "Hxs") as %Hlen. rewrite -Hlen.
    iApply (pointer_array_bounds with "Hps"). intros ->. by destruct xs.
  Qed.

  Definition counts arg (p : parameters O) :=
    val_to_Z (nargs arg) i32 = Some (Z.of_nat (positional_count (arguments p))) /\
    val_to_Z (nkws arg) i32 = Some (Z.of_nat (length (vector_keywords (arguments p)))) /\
    val_to_Z (ndefs arg) i32 = Some (Z.of_nat (length (defaults p))).

  Definition extended_input arg env p : iProp Σ :=
    (⌜counts arg p⌝ ∗ input (basic arg) env ∗
      array (args arg) (vector_positional (arguments p)) ∗
      array (kws arg) (interleave (vector_keywords (arguments p))) ∗
      array (defs arg) (defaults p) ∗
      live_argument receiver (kwdefs arg) (keyword_defaults p) ∗
      live_argument receiver (closed arg) (closure p))%I.

  Definition eval_api (api : loc) :=
    eval_spec m runtime input (object_binding owned (call_eval api)).

  Definition extended_api (api : loc) :=
    extended_spec m runtime extended_input (max_int i32) (optional_ref owned)
      (projected_binding (call_extended api) id).

  Definition frame_api (api : loc) :=
    frame_spec m runtime receiver (object_binding owned (call_ptr api)).

  Definition frame_ex_api (api : loc) :=
    frame_ex_spec m runtime receiver (λ v n, val_to_Z v i32 = Some n)
      (object_binding owned (call_frame_ex api)).

  Lemma wp_positional api arg env p w :
    valid m w env p -> safe_counts (max_int i32) p -> vector_keywords (arguments p) = [] ->
    extended_api api -∗ extended_input arg env p -∗ runtime w None -∗
    WP call_extended api arg {{ v, extended_input arg env p ∗
      object_post runtime owned (λ out, eval_extended m env p w
        (match out with Returned x => Returned (Some x) | Raised e => Raised e end)) v }}.
  Proof.
    iIntros (Hv Hcounts Hempty) "Hapi Harg Hw".
    iPoseProof (run_no_keywords m runtime extended_input (max_int i32) (optional_ref owned)
      (projected_binding (call_extended api) id) arg env p w Hv Hcounts Hempty
      with "Hapi Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". iDestruct "H" as (out after Hrun) "[Hr Hw]".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Variable owned_exception : loc -> E -> iProp Σ.

  Definition capture_post := captured m runtime input pointer_value owned
    (Iris.Reference.optional_owned pointer_value owned_exception).

  Definition capture_start (take : loc) arg env w v : iProp Σ :=
    (∃ p, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ((⌜p.2 <> 0⌝ ∗ capture_post arg env w v) ∨
       (⌜p = NULL_loc⌝ ∗ WP Call (Val take) [] {{ capture_post arg env w }})))%I.

  Definition test_owned : iProp Σ :=
    (□ ∀ p x, owned p x -∗ wp_if_precond p ∗ owned p x)%I.

  Lemma wp_capture_start api take arg env w :
    valid m w env empty ->
    eval_api api -∗ get_raised_spec runtime owned_exception take -∗
    test_owned -∗ input arg env -∗ runtime w None -∗
    WP call_eval api arg {{ capture_start take arg env w }}.
  Proof.
    iIntros (Hv) "Hapi Htake Htest Harg Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_capture m runtime input pointer_value owned
      (Iris.Reference.optional_owned pointer_value owned_exception) wp_if_precond
      (projected_binding (call_eval api) id) (projected_binding (λ _ : unit, Call (Val take) []) id)
      arg env w Hv with "Hapi Htake Htest Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[H|[%Hnull Hcall]]".
    - iDestruct "H" as (p [Hp Hnz]) "[Ht Hpost]".
      iExists p. iFrame "Ht". iSplit; first done. iLeft. by iFrame.
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iRight. by iFrame.
  Qed.
End Evaluation.
