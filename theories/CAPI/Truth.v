From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract Truth.
From SnakeEyes.CAPI Require Import Unary Binding.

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

  (* Interpret the logical truth value before applying IsTrue or LogicalNot.
     Errors use -1 for either operation. *)
  Definition truth_binding op (api : loc) : binding Σ loc (api_result bool Exception) :=
    caesium_binding (call_ptr api)
      (λ v out, val_to_Z v i32 = Some (encode_result (truth_int op) (-1) out).1).

  Theorem truth_spec_equiv op api :
    truth_spec op api ⊣⊢ generic_truth_spec slots invoke_bool invoke_len runtime receiver
                                           (truth_binding op api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p o w) "Hp Hw";
      iPoseProof ("Hapi" with "Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hv".
    - iDestruct "Hv" as (out after Hcall) "Hresult". iExists out.
      destruct out; iDestruct "Hresult" as "[$ Hresult]"; iExists after; by iFrame.
    - iDestruct "Hv" as (out Hr) "Hpost".
      iDestruct "Hpost" as (after Hcall) "[Hp Hw]". iExists out, after.
      destruct out; by iFrame.
  Qed.

  Lemma wp_default_truth op f p o w :
    select_truth (slots w o) = DefaultTrue ->
    truth_spec op f -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr f p {{ v, ⌜val_to_Z v i32 = Some (truth_int op true)⌝ ∗
                          receiver p o ∗ runtime w None }}.
  Proof.
    iIntros (Hroute) "Hapi Hp Hw". iEval (rewrite truth_spec_equiv) in "Hapi".
    iPoseProof (run_default_truth slots invoke_bool invoke_len runtime receiver
      (truth_binding op f) p o w Hroute with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iDestruct "Hv" as (out Hr) "(-> & $ & $)". done.
  Qed.
End Truth.
