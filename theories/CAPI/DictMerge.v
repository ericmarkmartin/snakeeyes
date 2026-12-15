From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result DictMerge.
From SnakeEyes.Iris Require Import Contract DictMerge.
From SnakeEyes.CAPI Require Import Binary Binding Status.

Definition merge_flag (f : val) replace :=
  exists n, val_to_Z f i32 = Some n /\ replace = bool_decide (n ≠ 0).

Section Merge.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : merge_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition merge_api source (api : loc) :=
    generic_merge_spec model runtime receiver merge_flag source
      (int_binding status_code (λ a : loc * loc * val, Call (Val api)
        [Val a.1.1; Val a.1.2; Val a.2])).

  (* The update entry always replaces and never tries a pair stream. *)
  Definition update_api (api : loc) :=
    generic_merge_spec model runtime receiver (λ _ : unit, λ b, b = true) FromMapping
      (int_binding status_code (λ a : loc * loc * unit, call_pair api a.1.1 a.1.2)).

  Lemma wp_update_self api p q d w :
    valid_target model d w -> direct model d w = true ->
    update_api api -∗ receiver p d -∗ receiver q d -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
       receiver p d ∗ receiver q d ∗ runtime w None }}.
  Proof.
    iIntros (Hd Hsource) "Hapi Hp Hq Hw".
    iPoseProof (run_merge_self model runtime receiver (λ _ : unit, λ b, b = true)
      (int_binding status_code (λ a : loc * loc * unit, call_pair api a.1.1 a.1.2))
      p q tt d true w Hd eq_refl Hsource with "Hapi Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out Hz) "(-> & $ & $ & $)". done.
  Qed.
End Merge.
