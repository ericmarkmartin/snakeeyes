From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack StackThree Ternary.
From SnakeEyes.CPython Require Import Thread VectorDispatchFrame BoundCallFrame BoundCallCode.

Local Open Scope string_scope.

Section Public.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  (* The public entry contributes only the thread-state read. Both the
     tuple and the optional keyword dictionary are passed unchanged. *)
  Theorem wp_PyObject_Call api internal get t w p a k (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyObject_Call internal get) -∗
    thread_get runtime get t -∗ runtime w None -∗
    (runtime w None -∗ WP bc_call internal t p a k {{ Φ }}) -∗
    WP call_three api p (val_of_loc a) k {{ Φ }}.
  Proof.
    iIntros "Hapi Hthread Hw Hcall".
    iApply (wp_three_frame _ "callable" "args" "kwargs" (impl_PyObject_Call internal get)
      _ _ _ _ _ eq_refl eq_refl eq_refl with "Hapi").
    iIntros (b c d locals Hp Ha Hk) "Hp Ha Hk Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|h [|? ?]]; try discriminate.
    iDestruct "Hlocals" as "[Ht _]".
    vd_jump. iApply (wps_get_thread with "Hthread Hw Ht"). iIntros (Ht) "Ht Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_wand with "(Hcall Hw)"). iIntros (v) "Hout". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
    by iFrame.
  Qed.
End Public.
