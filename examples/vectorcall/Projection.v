From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Methods
  VectorArguments VectorCall VectorForward VectorCases.
From SnakeEyes.CAPI Require Import Binary Reference VectorCall.
From SnakeEyes.Examples.VectorCall Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : vector_world -> option vector_error -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable address : nat -> loc.
  Variable client api p : loc.
  Local Notation named := (vector_api vm runtime receiver owned address MethodEntry).
  Local Notation arg := (λ x, live_argument receiver (address x) (Some x)).
  Local Notation params fr := (arguments receiver address MethodEntry fr (Some 11%nat)
    (method_input 6%nat vm_args)).
  Local Notation start := (before_vector VectorSuccess).

  (* The stack-local argument array in client_method_zero holds the
     receiver. The very same function can take it or skip it. *)
  Lemma wp_zero_projected x value after :
    live (heap_of vm start) x ->
    effect_at (run_vector x vm_empty) start (Returned value) after ->
    fntbl_entry client (impl_client_method_zero api) -∗ named api -∗
    receiver p 9%nat -∗ arg x -∗ runtime start None -∗
    WP call_pair client p (address x) {{ v, receiver p 9%nat ∗ arg x ∗
      optional_ref owned (Some value) v ∗ runtime after None }}.
  Proof.
    iIntros (Hlive Hknown) "Hfn Hapi Hp Hx Hw".
    iPoseProof (wp_method_zero vm runtime receiver owned address client api p 9%nat x start
      (or_introl (eq_refl _)) Hlive with "Hfn Hapi Hp Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out final Hstep) "H".
    destruct (proj1 (Hknown out final) Hstep) as [-> ->]. iExact "H".
  Qed.

  Lemma wp_direct_self :
    fntbl_entry client (impl_client_method_zero api) -∗ named api -∗
    receiver p 9%nat -∗ arg 2%nat -∗ runtime start None -∗
    WP call_pair client p (address 2%nat) {{ v, receiver p 9%nat ∗ arg 2%nat ∗
      optional_ref owned (Some 2%nat) v ∗
      runtime (after_function (Target 4%nat (Some 2%nat)) (method_input 2%nat vm_empty) start) None }}.
  Proof.
    exact (wp_zero_projected 2%nat _ _ (ex_intro _ (vm_obj 0%nat) (eq_refl _)) direct_self).
  Qed.

  Lemma wp_shadow_no_self :
    fntbl_entry client (impl_client_method_zero api) -∗ named api -∗
    receiver p 9%nat -∗ arg 1%nat -∗ runtime start None -∗
    WP call_pair client p (address 1%nat) {{ v, receiver p 9%nat ∗ arg 1%nat ∗
      optional_ref owned (Some 12%nat) v ∗
      runtime (after_function (Target 4%nat None) vm_empty start) None }}.
  Proof.
    exact (wp_zero_projected 1%nat _ _ (ex_intro _ (vm_shadow 0%nat) (eq_refl _)) shadow_no_self).
  Qed.

  Lemma wp_projected fr w answer final :
    effect_at (run_vector 6%nat vm_args) w answer final ->
    fntbl_entry client (impl_client_method api) -∗ named api -∗
    receiver p 9%nat -∗ params fr -∗ runtime w None -∗
    WP invoke_vector client (p,fr) {{ v, receiver p 9%nat ∗ params fr ∗
      new_ref_result runtime owned answer final v }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi Hp Hargs Hw".
    iPoseProof (wp_vector vm runtime receiver owned address MethodEntry client api
      with "Hfn Hapi") as "#Hclient".
    iPoseProof ("Hclient" $! p fr 9%nat (Some 11%nat) (method_input 6%nat vm_args) w
      with "[] Hp Hargs Hw") as "H".
    { iPureIntro. apply vm_ready. by exists (vm_obj 3%nat). }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]".
    iDestruct "H" as (after Hstep) "[[$ $] Hw]".
    destruct (proj1 (Hknown out after) Hstep) as [-> ->]. destruct answer; by iFrame.
  Qed.

  Lemma wp_replacing_getter fr mode :
    fntbl_entry client (impl_client_method api) -∗ named api -∗
    receiver p 9%nat -∗ params fr -∗ runtime (before_vector mode) None -∗
    WP invoke_vector client (p,fr) {{ v, receiver p 9%nat ∗ params fr ∗
      new_ref_result runtime owned (first_answer mode) (first_after mode) v }}.
  Proof. exact (wp_projected fr _ _ _ (first_callback mode)). Qed.

  Lemma wp_after_replacement fr :
    fntbl_entry client (impl_client_method api) -∗ named api -∗
    receiver p 9%nat -∗ params fr -∗ runtime (first_vector VectorSuccess) None -∗
    WP invoke_vector client (p,fr) {{ v, receiver p 9%nat ∗ params fr ∗
      optional_ref owned (Some 12%nat) v ∗ runtime second_vector None }}.
  Proof. exact (wp_projected fr _ _ _ callback_after_replacement). Qed.
End Clients.
