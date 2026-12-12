From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.CAPI Require Import Unary.

Section Truth.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable slots : World -> Object -> option Slot * option Slot.
  Variable invoke_bool : Slot -> Object -> World -> api_result bool Exception -> World -> Prop.
  Variable invoke_len : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition truth_post op p o w v : iProp Σ :=
    (∃ out after, ⌜truth_call slots invoke_bool invoke_len o w out after⌝ ∗
       let '(r, err) := encode_result (truth_int op) (-1) out in
       ⌜val_to_Z v i32 = Some r⌝ ∗ receiver p o ∗ runtime after err)%I.

  Definition truth_spec op (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
        WP call_ptr f p {{ truth_post op p o w }})%I.

  Lemma wp_default_truth op f p o w :
    select_truth (slots w o) = DefaultTrue ->
    truth_spec op f -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr f p {{ v, ⌜val_to_Z v i32 = Some (truth_int op true)⌝ ∗
                          receiver p o ∗ runtime w None }}.
  Proof.
    iIntros (Hroute) "#Hapi Hp Hw".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (out after Hcall) "H".
    destruct (truth_default_result _ _ _ _ _ _ _ Hroute Hcall) as [-> ->]. done.
  Qed.
End Truth.
