From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack Reference Calls Status.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  ReferenceTemps CompareCode CompareFrame.

Local Open Scope string_scope.

Section Truth.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable truth : O -> effect W bool E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : bool_symbols.

  (* An exact bool has truth equal to its address test against True.
     All other objects go through the effectful PyObject_IsTrue. *)
  Definition cb_heap : iProp Σ :=
    (□ ∀ r z w,
      let P := (owned r z ∗ runtime w None)%I in
      valid_pointer P r ∗ valid_pointer P (cb_true env) ∗
      (P -∗ ∃ t (R : iProp Σ),
        object_type r t ∗ R ∗ valid_pointer R t ∗ valid_pointer R (cb_bool env) ∗
        ⌜same_type t (cb_bool env) = true ->
          truth z w (Returned (bool_decide (r.2 = (cb_true env).2))) w⌝ ∗
        (object_type r t -∗ R -∗ P)))%I.

  Definition cb_truth : iProp Σ :=
    (□ ∀ r z w, owned r z -∗ runtime w None -∗
      WP call_ptr (cb_is_true env) r {{ v, owned r z ∗ bool_post runtime (truth z w) v }})%I.

  Definition cb_drop : iProp Σ :=
    (□ ∀ r z w err, owned r z -∗ runtime w err -∗
      WP call_ptr (cb_decref env) r {{ _, ∃ after, ⌜release z err w after⌝ ∗ runtime after err }})%I.

  Definition cb_helpers : iProp Σ :=
    (cb_heap ∗ cb_truth ∗ cb_drop ∗
     fntbl_entry (cb_get_type env) impl_Py_TYPE ∗
     fntbl_entry (cb_is_type env) (impl_Py_IS_TYPE (cb_get_type env)))%I.

  (* Save the integer first, then drop the temporary, preserving the
     pending exception from the truth test even across finalization. *)
  Lemma wps_cb_save f r z w v Φ :
    has_layout_loc (cf_result f) void* ->
    cb_drop -∗ owned r z -∗ bool_post runtime (truth z w) v -∗
    cf_result f ↦ val_of_loc r -∗ cf_extra f ↦|it_layout i32| -∗
    (cf_result f ↦|void*| -∗ cf_extra f ↦|it_layout i32| -∗
      bool_post runtime (cleanup release z (truth z) w) v -∗ Φ v) -∗
    WPs (Val (cf_extra f) <-{IntOp i32} Val v; Goto "#3") {{ cb_blocks env f, Φ }}.
  Proof.
    iIntros (Hr) "#Hdrop Hz Hout Hr He Hnext".
    iDestruct "Hout" as (out mid Htruth) "Hstatus".
    iAssert (⌜val_to_Z v i32 = Some (encode_result bool_code (-1) out).1⌝ ∗
      runtime mid (pending out))%I with "[Hstatus]" as "[%Hv Hw]". { by destruct out. }
    iApply (wps_store _ _ _ (IntOp i32) with "He"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (He) "He". compare_jump.
    iPoseProof ("Hdrop" with "Hz Hw") as "Hcall".
    iApply (wps_release_local _ _ _ _ _ _ _ Hr with "Hr Hcall").
    iIntros "Hr Hafter". iDestruct "Hafter" as (after Hrelease) "Hw".
    wps_bind. iApply (wp_int_local _ _ _ _ _ He Hv with "He"). iIntros "He".
    iPoseProof (forget_int _ _ _ _ He Hv with "He") as "He". iApply wps_return.
    iApply ("Hnext" with "Hr He"). iExists out, after.
    iSplit; first by iPureIntro; exists mid. by destruct out; iFrame.
  Qed.

  Lemma wps_cb_exact f r z w Φ :
    has_layout_loc (cf_result f) void* ->
    truth z w (Returned (bool_decide (r.2 = (cb_true env).2))) w ->
    cb_heap -∗ cb_drop -∗ owned r z -∗ runtime w None -∗
    cf_result f ↦ val_of_loc r -∗ cf_extra f ↦|it_layout i32| -∗
    (∀ v, cf_result f ↦|void*| -∗ cf_extra f ↦|it_layout i32| -∗
      bool_post runtime (cleanup release z (truth z) w) v -∗ Φ v) -∗
    WPs Goto "#4" {{ cb_blocks env f, Φ }}.
  Proof.
    iIntros (Hr Htruth) "#Hheap #Hdrop Hz Hw Hr He Hnext".
    iDestruct ("Hheap" $! r z w) as "(#Hvalid & #Htrue & _)".
    iAssert (loc_in_bounds r 0) as "#Hbr".
    { iDestruct ("Hvalid" with "[$Hz $Hw]") as "[$ _]". }
    iAssert (loc_in_bounds (cb_true env) 0) as "#Hbt".
    { iDestruct ("Htrue" with "[$Hz $Hw]") as "[$ _]". }
    compare_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply wp_right_operand. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_ptr_relop with "Hbr Hbt");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hvalid" with "[$Hz $Hw]") as "[_ $]". }
    iSplit. { iDestruct ("Htrue" with "[$Hz $Hw]") as "[_ $]". }
    iNext. iApply (wps_cb_save _ _ _ w _ _ Hr with "Hdrop Hz [Hw] Hr He").
    - iExists (Returned (bool_decide (r.2 = (cb_true env).2))), w.
      iSplit; first done. iFrame. iPureIntro. by rewrite i2v_bool_Some; case_bool_decide.
    - iApply "Hnext".
  Qed.

  Lemma wps_cb_truth f r z w Φ :
    has_layout_loc (cf_result f) void* ->
    cb_helpers -∗ owned r z -∗ runtime w None -∗
    cf_result f ↦ val_of_loc r -∗ cf_extra f ↦|it_layout i32| -∗
    (∀ v, cf_result f ↦|void*| -∗ cf_extra f ↦|it_layout i32| -∗
      bool_post runtime (cleanup release z (truth z) w) v -∗ Φ v) -∗
    WPs Goto "#2" {{ cb_blocks env f, Φ }}.
  Proof.
    iIntros (Hr) "(#Hheap & #Htest & #Hdrop & #Htype & #His) Hz Hw Hr He Hnext".
    iDestruct ("Hheap" $! r z w) as "(_ & _ & Hopen)".
    iDestruct ("Hopen" with "[$Hz $Hw]") as (t R) "(Hobj & HR & #Ht & #Hbool & %Hexact & Hclose)".
    iPoseProof (read_Py_IS_TYPE _ _ r with "Ht Hbool Htype His") as "#Hcheck".
    iPoseProof (read_local _ r Hr) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Harg".
    compare_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "Hr"). iIntros "Hr". iApply @wp_value.
    iApply ("Hcheck" with "[$Hobj $HR]"). iIntros (v Hv) "[Hobj HR]".
    iDestruct ("Hclose" with "Hobj HR") as "[Hz Hw]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (same_type t (cb_bool env)).
    - by iApply (wps_cb_exact _ _ _ _ _ Hr (Hexact eq_refl) with "Hheap Hdrop Hz Hw Hr He Hnext").
    - compare_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_wand with "(Htest Hz Hw)"). iIntros (b) "[Hz Htruth]".
      iApply (wps_cb_save _ _ _ _ _ _ Hr with "Hdrop Hz Htruth Hr He"). iApply "Hnext".
  Qed.
End Truth.
