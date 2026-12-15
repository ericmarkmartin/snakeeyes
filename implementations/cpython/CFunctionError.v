From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef CFunctions.
From SnakeEyes.CAPI Require Import Unary Binary CString Errors.
From SnakeEyes.CPython Require Import Fields BufferRequest CFunctionNewCode CFunctionFrame
  CFunctionStorage CFunctionAlloc.

Local Open Scope string_scope.

Definition flags_literal := abstract_bytes "%s() method: bad call flags".
Definition class_literal (missing : bool) :=
  abstract_bytes (if missing then "attempting to create PyCMethod with a METH_METHOD flag but no class"
    else "attempting to create PyCFunction with class but no METH_METHOD flag").
Definition class_message e (missing : bool) :=
  if missing then missing_class_text e else unexpected_class_text e.
Definition class_rejection (missing : bool) := if missing then MissingClass else UnexpectedClass.

Section Diagnostics.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge : loc -> O -> iProp Σ.
  Variable tracked : W -> convention -> loc -> iProp Σ.

  (* The checked PyErr_Format adapter has one string argument. It
     receives the actual read fraction of the method name. *)
  Definition flags_error e : iProp Σ :=
    (□ ∀ (b : builtin O Fn) w, ⌜method_check b = Rejected BadCallFlags⌝ -∗ runtime w None -∗
      ∃ q exc, ⌜has_layout_loc (system_error_cell e) void*⌝ ∗
        system_error_cell e ↦{q} val_of_loc exc ∗ cstring (bad_flags_text e) flags_literal ∗
        (∀ name r, system_error_cell e ↦{q} val_of_loc exc -∗
          cstring (bad_flags_text e) flags_literal -∗
          cstring_fraction name r (method_name (definition b)) -∗
          WP Call (Val (method_format_error e)) [Val exc;Val (bad_flags_text e);Val name]
            {{ _, raised_post runtime (invalid m (definition b) BadCallFlags w) }}))%I.

  Definition class_error e : iProp Σ :=
    (□ ∀ (b : builtin O Fn) w missing, ⌜method_check b = Rejected (class_rejection missing)⌝ -∗ runtime w None -∗
      ∃ q exc, ⌜has_layout_loc (system_error_cell e) void*⌝ ∗
        system_error_cell e ↦{q} val_of_loc exc ∗ cstring (class_message e missing) (class_literal missing) ∗
        (system_error_cell e ↦{q} val_of_loc exc -∗
          cstring (class_message e missing) (class_literal missing) -∗
          WP call_pair (method_set_error e) exc (class_message e missing)
            {{ _, raised_post runtime (invalid m (definition b) (class_rejection missing) w) }}))%I.

  Lemma wps_method_error blocks frame e a b om op vector why w (v : val) :
    method_layout frame -> method_check b = Rejected why ->
    method_stack frame a om op vector -∗ method_inputs receiver a b -∗
    raised_post runtime (invalid m (definition b) why w) -∗
    WPs (expr: Val v; Return (Val NULL_loc)) {{ blocks,
      method_return m runtime receiver edge tracked e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck) "Hstack Hinputs Herr". iApply wps_exprs.
    iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iApply (finish_method _ _ _ _ _ _ _ Hl with "Hstack").
    iFrame "Hinputs". iLeft. iSplit; first done.
    iDestruct "Herr" as (err after Hraise) "Hw". iExists err, after. iFrame.
    iPureIntro. by rewrite /build_method /create -/(method_check b) Hcheck /reject; exists err.
  Qed.

  Lemma wps_flags_error e frame a b w :
    method_layout frame -> method_check b = Rejected BadCallFlags ->
    flags_error e -∗ method_name_cell (arg_def a) (definition b) -∗
    method_stack frame a None None None -∗ method_inputs receiver a b -∗ runtime w None -∗
    WPs Goto "#23" {{ method_blocks e frame,
      method_return m runtime receiver edge tracked e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck) "#Herror Hname [(Hd & Hs & Hm & Hc) Hlocals] Hinputs Hw".
    iDestruct "Hname" as (name r) "[Hptr Hbytes]".
    iDestruct ("Herror" $! b w with "[] Hw") as
      (q exc Hcell) "(Hcell & Hfmt & Hcall)"; first done.
    iPoseProof (read_local _ (arg_def a) (proj1 Hl)) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct_methoddef "ml_name" name
      ltac:(by eexists) with "Hlocal") as "#Hread".
    method_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply ("Hread" with "[$Hd $Hptr]"). iIntros "[Hd _]".
    iApply (wp_wand with "(Hcall Hcell Hfmt Hbytes)"). iIntros (v) "Herr".
    by iApply (wps_method_error _ _ _ a _ None None None _ _ _ Hl Hcheck
      with "[$Hd $Hs $Hm $Hc $Hlocals] Hinputs Herr").
  Qed.

  Lemma wp_class_diagnostic e (b : builtin O Fn) w missing :
    method_check b = Rejected (class_rejection missing) ->
    class_error e -∗ runtime w None -∗
    WP Call (Val (method_set_error e)) [(use{PtrOp} (Val (system_error_cell e)))%E;
         AddrOf (Val (class_message e missing))]
      {{ _, raised_post runtime (invalid m (definition b) (class_rejection missing) w) }}.
  Proof.
    iIntros (Hcheck) "#Herror Hw".
    iDestruct ("Herror" $! b w missing with "[] Hw") as
      (q exc Hcell) "(Hcell & Hmsg & Hcall)"; first done.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    by iApply ("Hcall" with "Hcell Hmsg").
  Qed.

  Lemma wps_class_error e frame a b w vector (missing : bool) :
    method_layout frame -> method_check b = Rejected (class_rejection missing) ->
    class_error e -∗ method_stack frame a None (Some NULL_loc) vector -∗
    method_inputs receiver a b -∗ runtime w None -∗
    WPs Goto (if missing then "#8" else "#14") {{ method_blocks e frame,
      method_return m runtime receiver edge tracked e frame a b w }}.
  Proof.
    iIntros (Hl Hcheck) "#Herror Hstack Hinputs Hw".
    iPoseProof (wp_class_diagnostic _ _ _ _ Hcheck with "Herror Hw") as "Hcall".
    destruct missing; simpl; method_jump; wps_bind;
      iApply (wp_wand with "Hcall"); iIntros (v) "Herr";
      by iApply (wps_method_error _ _ _ _ _ _ _ _ _ _ _ Hl Hcheck with "Hstack Hinputs Herr").
  Qed.
End Diagnostics.
