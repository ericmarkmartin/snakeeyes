From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace VectorCall VectorCases
  StackCall ArgumentBoundary.
From SnakeEyes.CAPI Require Import Unary Binary Reference BuildValue ArgumentStack.
From SnakeEyes.Examples.VariadicCalls Require Import Code Proof.

Section Stack.
  Context `{!refinedcG Σ}.
  Variable mem : stack_memory vector_world vector_error.
  Variable runtime : vector_world -> option vector_error -> iProp Σ.
  Variable receive owned : loc -> nat -> iProp Σ.
  Variable client api p n : loc.
  Local Notation ref := (live receive).
  Local Notation objects := (stack_api vm mem runtime receive owned).
  Local Notation result := (new_ref_result runtime owned).

  Theorem wp_six_known w answer last :
    effect_at (six_call mem) w answer last ->
    fntbl_entry client (impl_client_six api) -∗ objects FunctionEntry 7 api -∗
    ref p 4%nat -∗ runtime w None -∗
    WP call_ptr client p {{ out, ref p 4%nat ∗ result answer last out }}.
  Proof.
    iIntros (Hstep) "Hfn Hapi Hp Hw".
    iPoseProof (wp_six vm mem runtime receive owned client api p 4%nat w
      with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r after Hr) "H".
    destruct (proj1 (Hstep r after) Hr) as [-> ->]. done.
  Qed.

  Theorem wp_five_known w answer last :
    effect_at (five_call mem) w answer last ->
    fntbl_entry client (impl_client_method_five api) -∗ objects MethodEntry 7 api -∗
    ref p 6%nat -∗ ref n 9%nat -∗ runtime w None -∗
    WP call_pair client p n {{ out, ref p 6%nat ∗ ref n 9%nat ∗ result answer last out }}.
  Proof.
    iIntros (Hstep) "Hfn Hapi Hp Hn Hw".
    iPoseProof (wp_method_five vm mem runtime receive owned client api p n 6%nat 9%nat w
      with "Hfn Hapi Hp Hn Hw") as "H"; first by left.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after Hr) "H".
    destruct (proj1 (Hstep r after) Hr) as [-> ->]. done.
  Qed.

  Corollary wp_six_no_space w e mid :
    effect_at (reserve mem 6) w (Raised e) mid ->
    fntbl_entry client (impl_client_six api) -∗ objects FunctionEntry 7 api -∗
    ref p 4%nat -∗ runtime w None -∗
    WP call_ptr client p {{ out, ref p 4%nat ∗ result (Raised e) mid out }}.
  Proof. intros H. exact (wp_six_known _ _ _ (six_error mem _ _ _ H)). Qed.

  Corollary wp_first_five mode :
    fntbl_entry client (impl_client_method_five api) -∗ objects MethodEntry 7 api -∗
    ref p 6%nat -∗ ref n 9%nat -∗ runtime (before_vector mode) None -∗
    WP call_pair client p n {{ out, ref p 6%nat ∗ ref n 9%nat ∗
      result (boundary_answer mode) (boundary_after mode) out }}.
  Proof. exact (wp_five_known _ _ _ (first_five mem mode)). Qed.

  Corollary wp_second_no_space e mid :
    effect_at (reserve mem 6) rebound_world (Raised e) mid ->
    fntbl_entry client (impl_client_method_five api) -∗ objects MethodEntry 7 api -∗
    ref p 6%nat -∗ ref n 9%nat -∗ runtime rebound_world None -∗
    WP call_pair client p n {{ out, ref p 6%nat ∗ ref n 9%nat ∗
      result (Raised e) (unbound_release (Some e) mid) out }}.
  Proof. intros H. exact (wp_five_known _ _ _ (second_error mem _ _ H)). Qed.

  Corollary wp_second_five mid last :
    effect_at (reserve mem 6) rebound_world (Returned tt) mid ->
    (∀ after, free mem 6 (pending (function_answer (vector_scenario mid) six_args))
      (vector_log mid (FunctionArgs six_args)) after <-> after = last) ->
    let answer := function_answer (vector_scenario mid) six_args in
    fntbl_entry client (impl_client_method_five api) -∗ objects MethodEntry 7 api -∗
    ref p 6%nat -∗ ref n 9%nat -∗ runtime rebound_world None -∗
    WP call_pair client p n {{ out, ref p 6%nat ∗ ref n 9%nat ∗
      result answer (unbound_release (pending answer) last) out }}.
  Proof. intros Hget Hfree. exact (wp_five_known _ _ _ (second_buffered mem _ _ Hget Hfree)). Qed.
End Stack.
