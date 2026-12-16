From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Floating
  FloatMethods NumberFloat.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.NumberFloat.
From SnakeEyes.CAPI Require Import Unary Reference ObjectCall Conversion Floating.

Section Conversions.
  Context `{!refinedcG Σ} {W O E D : Type}.
  Variable p : float_methods W O E D.
  Variable parse : O -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable decode : val -> option D.
  Local Notation fp := (arithmetic p).
  Local Notation object := (conversion_post runtime receiver owned).

  Definition float_spec api := Iris.NumberFloat.float_spec p parse runtime receiver
    (object_binding owned (call_ptr api)).
  Definition double_spec api := Iris.NumberFloat.double_spec p runtime receiver
    (extract_binding fp decode api).

  (* Reuse the ABI convention for an opaque double and the runtime's
     exception indicator. The same encoding may also be a real value. *)
  Definition double_result out after v : iProp Σ :=
    (⌜represents decode v (encode_result id (minus_one fp) out).1⌝ ∗
      runtime after (pending out))%I.

  Definition double_post q x w v : iProp Σ :=
    (receiver q x ∗ ∃ out after,
      ⌜number_double p x w out after⌝ ∗ double_result out after v)%I.

  Theorem float_equiv api :
    float_spec api ⊣⊢ (□ ∀ q x w, receiver q x -∗ runtime w None -∗
      WP call_ptr api q {{ object q x (number_float p parse x w) }})%I.
  Proof.
    symmetry. exact (object_call_equiv runtime receiver owned (call_ptr api)
      (number_float p parse)).
  Qed.

  Theorem double_equiv api :
    double_spec api ⊣⊢ (□ ∀ q x w, receiver q x -∗ runtime w None -∗
      WP call_ptr api q {{ double_post q x w }})%I.
  Proof.
    iSplit; iIntros "#H !>" (q x w) "Hx Hw";
      iApply (wp_wand with "(H Hx Hw)"); iIntros (v) "Hr".
    - iDestruct "Hr" as (out Hd after Hstep) "[Hx Hw]".
      iFrame "Hx". iExists out,after. by iFrame.
    - iDestruct "Hr" as "[Hx Hr]". iDestruct "Hr" as (out after Hstep) "[%Hd Hw]".
      iExists out. iSplit; first done. iExists after. by iFrame.
  Qed.

  Lemma wp_float_known api q x w out after :
    effect_at (number_float p parse x) w out after ->
    float_spec api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr api q {{ v, receiver q x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    rewrite float_equiv. iIntros (Hknown) "#H Hx Hw".
    iApply (wp_wand with "(H Hx Hw)"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (actual last Hstep) "Hr". by apply Hknown in Hstep as [-> ->].
  Qed.

  Lemma wp_double_known api q x w out after :
    effect_at (number_double p x) w out after ->
    double_spec api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr api q {{ v, receiver q x ∗ double_result out after v }}.
  Proof.
    rewrite double_equiv. iIntros (Hknown) "#H Hx Hw".
    iApply (wp_wand with "(H Hx Hw)"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (actual last Hstep) "Hr". by apply Hknown in Hstep as [-> ->].
  Qed.

  Theorem float_refines old api :
    exact_payload p -> exact_boxes p -> exact_inputs p parse ->
    (∀ x w, projects_float p parse old x w) ->
    float_spec api -∗ conversion_spec old runtime receiver owned AsFloat api.
  Proof.
    intros Hp Hb Hi Hcov. rewrite conversion_spec_equiv.
    exact (Iris.NumberFloat.float_refines p parse runtime receiver old
      (object_binding owned (call_ptr api)) Hp Hb Hi Hcov).
  Qed.

  Theorem double_refines api :
    double_covered p ->
    double_spec api -∗ extract_spec fp runtime receiver decode FloatValue api.
  Proof.
    intros Hcov. rewrite extract_spec_equiv.
    exact (Iris.NumberFloat.double_refines p runtime receiver
      (extract_binding fp decode api) Hcov).
  Qed.
End Conversions.
