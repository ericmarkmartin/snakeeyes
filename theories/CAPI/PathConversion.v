From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text PathConversion.
From SnakeEyes.Iris Require Import Contract PathConversion.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding ObjectCall.

(* The normal success code is Py_CLEANUP_SUPPORTED in the pinned headers.
   Cleanup itself returns one. Both are nonzero. *)
Definition response_code code : Z :=
  match code with Converted => 131072 | Failed => 0 | Cleaned => 1 end.

Section Paths.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition path_api api :=
    path_spec model runtime receiver (object_binding owned_ref (call_ptr api)).

  Definition saved (p : loc) (old : val) : iProp Σ :=
    (⌜has_layout_loc p void* ∧ has_layout_val old void*⌝ ∗ p ↦ old)%I.

  Definition strong p obj : iProp Σ :=
    (∃ v, saved p v ∗ optional_ref owned_ref (Some obj) v)%I.

  Definition cleared p : iProp Σ :=
    (∃ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ saved p v)%I.

  Definition path_input p x := live_argument receiver p (Some x).

  Definition converter_binding (api : loc) : binding Σ (loc * loc) response :=
    caesium_binding (λ a, call_pair api a.1 a.2)
      (λ v code, val_to_Z v i32 = Some (response_code code)).

  Definition converter_api kind api :=
    converter_spec model runtime path_input NULL_loc saved strong cleared kind (converter_binding api).

  Lemma wp_passthrough kind api h p old x data w :
    view model w x = Some (kind,data) -> ~ In 0 data ->
    converter_api kind api -∗ path_input h x -∗ saved p old -∗ runtime w None -∗
    WP call_pair api h p {{ v, ⌜val_to_Z v i32 = Some 131072⌝ ∗
      path_input h x ∗ strong p x ∗ runtime w None }}.
  Proof.
    iIntros (Hx Hnul) "[Hapi _] Hh Hp Hw".
    iPoseProof (run_pass_through model runtime path_input saved strong kind
      (converter_binding api) h p old x data w Hx Hnul with "Hapi Hh Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (code Hv) "(-> & $ & $ & $)". done.
  Qed.
End Paths.
