From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Binary Ternary StackThree.
From SnakeEyes.CPython Require Import Fields MethodDispatch BufferMethods CFunctionClass
  ShortCircuit SlotTpCallFrame SlotTpCallCode UCS4Allocate.

Local Open Scope string_scope.

Record required_symbols := RequiredSymbols {
  required_attr_error : loc; required_probe : loc; required_set : loc; required_maybe : loc
}.

Definition required_body g :=
  impl_lookup_method (required_attr_error g) (required_probe g)
    (required_set g) (required_maybe g).

Local Ltac st_lookup_return Hr Hb :=
  st_jump; wps_bind; iApply (wp_ptr_local _ _ _ Hr with "Hr"); iIntros "Hr";
  iApply wps_return;
  iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr";
  iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb"; by iFrame.

Section Required.
  Context `{!refinedcG Σ}.

  Definition st_report g name (K : iProp Σ) :=
    (∃ cls q, ⌜has_layout_loc (required_attr_error g) void*⌝ ∗
      required_attr_error g ↦{q} val_of_loc cls ∗
      (required_attr_error g ↦{q} val_of_loc cls -∗
       WP call_pair (required_set g) cls name {{ _, K }}))%I.

  (* A miss requires the original attribute name as the exception's
     value. A getter that already raised must keep its own exception. *)
  Definition st_null_lookup g name (K : iProp Σ) :=
    (WP Call (Val (required_probe g)) [] {{ v,
      (⌜val_to_loc v = Some NULL_loc⌝ ∗ st_report g name K) ∨
      (∃ cls, ⌜v = val_of_loc cls⌝ ∗ loc_in_bounds cls 0 ∗ K) }})%I.

  Definition st_candidate g name (Φ : val -> iProp Σ) v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ st_null_lookup g name (Φ v)) ∨
      ∃ m, ⌜v = val_of_loc m⌝ ∗ loc_in_bounds m 0 ∗ Φ v)%I.

  (* Success bypasses PyErr_Occurred. The unbound out-parameter is
     simply forwarded, so no initialization is needed on a miss. *)
  Theorem wp_lookup_method g api p name u (Φ : val -> iProp Σ) :
    fntbl_entry api (required_body g) -∗
    WP lookup_method (required_maybe g) p name u {{ st_candidate g name Φ }} -∗
    WP lookup_method api p name u {{ Φ }}.
  Proof.
    iIntros "Hfn Hmaybe".
    iApply (wp_three_local void* "self" "attr" "unbound" "res" with "Hfn"); try done.
    iIntros (a b c r Ha Hb Hc) "Ha Hb Hc Hr".
    st_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "Hmaybe"). iIntros (v) "H".
    iAssert (⌜has_layout_val v void*⌝)%I as %Hv.
    { iDestruct "H" as "[[-> _]|H]"; first by iPureIntro; apply val_of_loc_n_length.
      iDestruct "H" as (m ->) "_". iPureIntro. apply val_of_loc_n_length. }
    iApply (wps_store _ _ _ PtrOp with "Hr"); first done.
    iIntros (Hr) "Hr". wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iDestruct "H" as "[[-> Hnull]|H]"; last first.
    - iDestruct "H" as (m ->) "[#Hm Hout]".
      iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_test_nonnull with "Hm"). iApply wp_and_false.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      st_jump. st_lookup_return Hr Hb.
    - iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done. iApply wp_and_true.
      iApply wp_left_operand. iApply wp_cast_int_null; first done. iNext.
      iApply wp_right_operand. iApply (wp_wand with "Hnull").
      iIntros (probe) "[[%Hz Hreport]|Hpending]".
      {
        iApply (wp_null_value_left _ _ Hz). iApply (wp_if_int _ _ _ _ _ 1); first done.
        iApply @wp_value. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        iDestruct "Hreport" as (cls q Hcls) "[Hcls Hset]".
        st_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hcls");
          [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
        iNext. iIntros (σ) "Hcls". rewrite mem_cast_id_loc.
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_wand with "(Hset Hcls)"). iIntros (ignored) "Hout".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        st_lookup_return Hr Hb. }
      iDestruct "Hpending" as (cls ->) "[#Hcls Hout]".
      iDestruct (loc_in_bounds_has_alloc_id with "Hcls") as %[id Hid].
      iApply (wp_null_left with "[]"); first by iApply wp_if_precond_alloc.
      rewrite (bool_decide_false (cls = NULL_loc)); last by intros ->.
      iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. st_jump. st_lookup_return Hr Hb.
  Qed.
End Required.
