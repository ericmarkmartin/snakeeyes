From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Floating NumberFloat
  FloatSceneGraph FloatGraph FloatDispatch FloatReentry.
From SnakeEyes.Iris Require Import Ownership GraphEdit.
From SnakeEyes.CAPI Require Import Unary Reference Exception Floating NumberFloat.
From SnakeEyes.Examples.Conversion Require Import Code NumberFloat.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ FloatSceneGraph.heap η).
  Local Notation p := (profile reenter).

  Variable loan owned : loc -> nat -> iProp Σ.
  Local Notation contract := (float_spec p no_number current loan owned).

  Theorem wp_source m client api q :
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    loan q source -∗ current (start m) None -∗
    WP call_ptr client q {{ v, loan q source ∗
      new_ref_result current owned (boxed_answer m) (boxed_end m) v }}.
  Proof.
    exact (wp_known_client p no_number current loan owned client api q source
      (start m) (boxed_answer m) (boxed_end m) (proj1 (source_result m))).
  Qed.

  Theorem wp_nested_exception client api q :
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    loan q source -∗ current (start NestedFailure) None -∗
    WP call_ptr client q {{ v, loan q source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      current (Scene NestedFailure true [Invoke original source; Warning;
        Invoke replacement source; Release FloatSceneGraph.strict (Some nested_error)]) (Some nested_error) }}.
  Proof. exact (wp_source NestedFailure client api q). Qed.

  (* Keep the first result while invoking the generated wrapper again.
     The second call observes the class written under the warning. *)
  Theorem wp_repeated client api q :
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    loan q source -∗ current (start Reenter) None -∗
    WP call_ptr client q {{ first,
      WP call_ptr client q {{ second, loan q source ∗
        optional_ref owned (Some (box_id MinusOne)) first ∗
        optional_ref owned (Some (box_id Seven)) second ∗ current second_end None }} }}.
  Proof.
    iIntros "#Hfn #Hapi Hx Hw".
    iPoseProof (wp_source Reenter client api q with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H").
    iIntros (first) "(Hx & Hfirst & Hw)".
    destruct repeated_call as (_ & _ & _ & Hsecond).
    iPoseProof (wp_known_client p no_number current loan owned client api q source
      (boxed_end Reenter) (Returned (box_id Seven)) second_end Hsecond
      with "Hfn Hapi Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (second) "(Hx & Hsecond & Hw)". by iFrame.
  Qed.

  Theorem wp_subclass client api q :
    fntbl_entry client (impl_client_float api) -∗ contract api -∗
    loan q FloatSceneGraph.strict -∗ current (start Reenter) None -∗
    WP call_ptr client q {{ v, loan q FloatSceneGraph.strict ∗ optional_ref owned (Some (box_id Seven)) v ∗
      current (emit (start Reenter) (Invoke replacement FloatSceneGraph.strict)) None }}.
  Proof.
    exact (wp_known_client p no_number current loan owned client api q FloatSceneGraph.strict (start Reenter)
      (Returned (box_id Seven)) _ (proj2 (strict_dispatch (start Reenter)))).
  Qed.
End Client.
