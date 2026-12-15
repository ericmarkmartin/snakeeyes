From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls Comparison.
From SnakeEyes.CAPI Require Import Branch Stack Status.
From SnakeEyes.CPython Require Import Fields TruthDispatch CompareFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Identity.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* Validity follows from the two live arguments and the current
     runtime together. The two addresses can denote the same object. *)
  Definition compare_identity : iProp Σ :=
    (□ ∀ p q x y w,
      let R := (receiver p x ∗ receiver q y ∗ runtime w None)%I in
      valid_pointer R p ∗ valid_pointer R q ∗
      (R -∗ ⌜identical model x y = bool_decide (p.2 = q.2)⌝))%I.

  Lemma cf_close_args ly f p q i op :
    cf_layout ly f -> val_to_Z i i32 = Some (comparison_code op) ->
    cf_args f p q i -∗ cf_left f ↦|void*| ∗ cf_right f ↦|void*| ∗ cf_op f ↦|it_layout i32|.
  Proof.
    iIntros ([Ha [Hb [Hc _]]] Hi) "(Ha & Hb & Hc)".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply (forget_int _ _ _ _ Hc Hi with "Hc").
  Qed.

  Definition cb_entry env f p q i (Φ : val -> iProp Σ) answer : iProp Σ :=
    match answer with
    | Some b => Φ (i2v (bool_code b) i32)
    | None => cf_args f p q i -∗ cf_result f ↦|void*| -∗ cf_extra f ↦|it_layout i32| -∗
        WPs Goto "#1" {{ cb_blocks env f, cf_post (it_layout i32) f Φ }}
    end.

  Lemma wps_compare_identity env f p q i x y op w (Φ : val -> iProp Σ) :
    cf_layout (it_layout i32) f -> val_to_Z i i32 = Some (comparison_code op) ->
    compare_identity -∗ cf_args f p q i -∗ cf_result f ↦|void*| -∗
    cf_extra f ↦|it_layout i32| -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    (receiver p x -∗ receiver q y -∗ runtime w None -∗
       cb_entry env f p q i Φ (identity_shortcut model op x y)) -∗
    WPs Goto "#0" {{ cb_blocks env f, cf_post (it_layout i32) f Φ }}.
  Proof.
    iIntros (Hl Hi) "#Hid (Ha & Hb & Hc) Hr He Hp Hq Hw Hnext".
    have [Ha [Hb [Hc _]]] := Hl.
    iDestruct ("Hid" $! p q x y w) as "(#Hvp & #Hvq & Heq)".
    iDestruct ("Heq" with "[$Hp $Hq $Hw]") as %Heq.
    iAssert (loc_in_bounds p 0) as "#Hbp".
    { iDestruct ("Hvp" with "[$Hp $Hq $Hw]") as "[$ _]". }
    iAssert (loc_in_bounds q 0) as "#Hbq".
    { iDestruct ("Hvq" with "[$Hp $Hq $Hw]") as "[$ _]". }
    compare_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop with "Hbp Hbq");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hvp" with "[$Hp $Hq $Hw]") as "[_ $]". }
    iSplit. { iDestruct ("Hvq" with "[$Hp $Hq $Hw]") as "[_ $]". }
    iNext. iApply wps_if; first apply i2v_bool_Some.
    iPoseProof ("Hnext" with "Hp Hq Hw") as "Hnext".
    iEval (rewrite /identity_shortcut /identity_result Heq) in "Hnext".
    case_bool_decide as Hsame; last first.
    { compare_jump. by iApply ("Hnext" with "[$Ha $Hb $Hc] Hr He"). }
    compare_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
    iApply (wp_int_eq _ _ _ _ 2 _ Hi); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (comparison_code op = 2)) eqn:Htwo.
    { have -> : op = Equal by destruct op; done.
      compare_jump. iApply wps_return.
      iDestruct (cf_close_args _ _ _ _ _ _ Hl Hi with "[$Ha $Hb $Hc]") as "(Ha & Hb & Hc)".
      by iFrame. }
    compare_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
    iApply (wp_int_eq _ _ _ _ 3 _ Hi); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (comparison_code op = 3)) eqn:Hthree.
    { have -> : op = Unequal by destruct op; done.
      compare_jump. iApply wps_return.
      iDestruct (cf_close_args _ _ _ _ _ _ Hl Hi with "[$Ha $Hb $Hc]") as "(Ha & Hb & Hc)".
      by iFrame. }
    compare_jump.
    have Hop : match op with Equal => Some true | Unequal => Some false | _ => None end = None.
    { by destruct op. }
    iEval (rewrite Hop) in "Hnext".
    by iApply ("Hnext" with "[$Ha $Hb $Hc] Hr He").
  Qed.
End Identity.
