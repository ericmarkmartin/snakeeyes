From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Stack Reference VectorCount VectorCall.
From SnakeEyes.CPython Require Import MethodDispatch MethodCleanup VectorFields
  VectorDispatchFrame VectorBridge VectorExport VectorMethodArgs VectorMethodFrame.

Local Open Scope string_scope.

Section Call.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t dec get : loc.

  Local Notation inputs := (arguments receiver address MethodEntry).
  Local Notation selected x f b := (selected_target x (f, b)).

  Definition vm_target_lend : iProp Σ :=
    (□ ∀ fn target, target_owned fn target -∗
       receiver fn (method_function target) ∗
       (receiver fn (method_function target) -∗ target_owned fn target))%I.

  Lemma wp_vm_invoke fr names x a fn callable unbound count mid :
    val_to_Z count u64 = Some (vm_adjust unbound (vm_raw fr (vm_input x a))) ->
    ready m FunctionEntry mid callable names (vm_arguments x a unbound) ->
    vm_target_lend -∗ vector_tstate_spec m runtime receiver owned address t (vc_dispatch env) -∗
    target_owned fn (selected x callable unbound) -∗
    inputs fr names (vm_input x a) -∗ runtime mid None -∗
    WP vector_invoke (vc_dispatch env) t fn (values_pointer (vm_forward fr unbound count))
         count (names_pointer fr) {{ v,
      target_owned fn (selected x callable unbound) ∗ inputs fr names (vm_input x a) ∗
      object_post runtime owned (direct m callable (vm_arguments x a unbound) mid) v }}.
  Proof.
    iIntros (Hcount Hready) "#Hlend #Hcall Htarget Hargs Hw".
    iDestruct ("Hlend" with "Htarget") as "[Hfn Hclose]".
    iDestruct (vm_forward_loan _ _ _ _ _ _ _ _ Hcount with "Hargs") as "[Hargs Hrestore]".
    iPoseProof ("Hcall" $! fn (vm_forward fr unbound count) callable names
      (vm_arguments x a unbound) mid with "[] Hfn Hargs Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hfn & Hargs & $)".
    iSplitL "Hfn Hclose"; [by iApply "Hclose"|by iApply "Hrestore"].
  Qed.

  Lemma wps_vm_call f p fr names x a fn callable unbound count mid Φ :
    vm_layout f ->
    val_to_Z count u64 = Some (vm_adjust unbound (vm_raw fr (vm_input x a))) ->
    ready m FunctionEntry mid callable names (vm_arguments x a unbound) ->
    vm_target_lend -∗ vector_tstate_spec m runtime receiver owned address t (vc_dispatch env) -∗
    drop_target_spec (methods m) runtime target_owned dec -∗
    vm_args f p (vm_forward fr unbound count) -∗
    vm_thread f ↦ val_of_loc t -∗ vm_fn f ↦ val_of_loc fn -∗
    vm_result f ↦|void*| -∗ vm_flag f ↦|it_layout i32| -∗
    target_owned fn (selected x callable unbound) -∗
    inputs fr names (vm_input x a) -∗ runtime mid None -∗
    (∀ v, inputs fr names (vm_input x a) -∗
      object_post runtime owned (forward m x a (callable, unbound) mid) v -∗ Φ v) -∗
    WPs Goto "#2" {{ vm_blocks env dec get f, vm_post f Φ }}.
  Proof.
    iIntros ((Hl & Hf & _ & Ht & _) Hcount Hready) "#Hlend #Hcall #Hdrop
      (Hp & Ha & Hn & Hk) Ht Hf Hr Hu Htarget Hargs Hw Hnext".
    have [_ [Ha [Hn Hk]]] := Hl.
    va_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hn Hcount with "Hn"). iIntros "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (va_forget _ p (values_pointer (vm_forward fr unbound count)) _ _ (names_pointer fr)
      Hl Hcount with "[$Hp $Ha $Hn $Hk]") as "Hlocals".
    iPoseProof (wp_vm_invoke fr names x a fn callable unbound count mid Hcount Hready
      with "Hlend Hcall Htarget Hargs Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Htarget & Hargs & Hpost)".
    iApply (wps_method_cleanup _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf with
      "Hdrop Hf Hr Htarget Hpost").
    iIntros "Hf Hr Hpost". iFrame. iApply ("Hnext" with "Hargs").
    by destruct a, unbound.
  Qed.
End Call.
