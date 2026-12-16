From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Methods CheckedMethod
  Floating ResultCheck ComplexMethods ComplexAccess ComplexTrace.
From SnakeEyes.CAPI Require Import Unary Floating.
Require SnakeEyes.Iris.ComplexMethods.

Section Extraction.
  Context `{!refinedcG Σ, Countable Id} {W Slot E D : Type}.
  Variable p : complex_methods W Id Slot E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable decode : val -> option D.
  Local Notation fp := (numbers p).

  Definition access_spec imag api :=
    Iris.ComplexMethods.access_spec p runtime receiver imag (extract_binding fp decode api).

  (* The installed probe refines control flow only. It uses the same
     double representation and sentinel as the original API. *)
  Theorem access_spec_equiv imag api :
    access_spec imag api ⊣⊢
    extract_spec (installed p) runtime receiver decode (part imag) api.
  Proof.
    rewrite extract_spec_equiv.
    exact (Iris.ComplexMethods.access_spec_equiv p runtime receiver imag
      (extract_binding fp decode api)).
  Qed.

  Lemma wp_access_known imag api q x w out after :
    effect_at (access p imag x) w out after ->
    access_spec imag api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr api q {{ v, receiver q x ∗
      ⌜represents decode v (encode_result id (minus_one fp) out).1⌝ ∗
      runtime after (pending out) }}.
  Proof.
    iIntros (Hknown) "#Hapi Hx Hw".
    iApply (wp_wand with "(Hapi Hx Hw)"). iIntros (v) "H".
    iDestruct "H" as (r Hv last Hstep) "[Hx Hw]".
    apply Hknown in Hstep as [-> ->]. by iFrame.
  Qed.
End Extraction.
