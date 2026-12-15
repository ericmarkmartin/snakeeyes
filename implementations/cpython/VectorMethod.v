From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Stack Branch Reference ObjectCall VectorCount VectorCall.
From SnakeEyes.CPython Require Import Fields Thread MethodDispatch ReferenceWrappers VectorFields
  VectorDispatchFrame VectorBridge VectorExport VectorMethodArgs VectorMethodFrame
  VectorMethodAdjust VectorMethodLookup VectorMethodCall.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Method.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t dec get : loc.

  (* Looking up a method can run user code. Its success must leave
     the forwarded vector valid in the resulting runtime state. *)
  Definition vm_preserve : iProp Σ :=
    (□ ∀ fr name names x a w callable unbound mid,
      ⌜ready m MethodEntry w name names (vm_input x a)⌝ -∗
      ⌜VectorCall.lookup_method m x name w (Returned (callable,unbound)) mid⌝ -∗
      arguments receiver address MethodEntry fr names (vm_input x a) -∗ runtime mid None -∗
      ⌜ready m FunctionEntry mid callable names (vm_arguments x a unbound)⌝)%I.

  Theorem wp_PyObject_VectorcallMethod api :
    fntbl_entry api (vector_method_body env dec get) -∗ thread_get runtime (vc_get env) t -∗
    vm_get_method m runtime receiver target_owned address get -∗ vm_preserve -∗
    vm_target_lend receiver target_owned -∗
    vector_tstate_spec m runtime receiver owned address t (vc_dispatch env) -∗
    drop_target_spec (methods m) runtime target_owned dec -∗
    vector_api m runtime receiver owned address MethodEntry api.
  Proof.
    iIntros "#Hapi #Hthread #Hlookup #Hpreserve #Hlend #Hcall #Hdrop !>"
      (p fr name names input w Hready) "Hp Hargs Hw".
    have [_ [Htext Hnonempty]] := Hready.
    destruct input as [[|x tail] keys]; first done.
    set a := VectorArgs tail keys.
    iAssert (⌜framed_count fr (Z.of_nat (positional_count (vm_input x a)))⌝)%I as %[_ Hv].
    { iDestruct "Hargs" as "[%Hframe _]". by iPureIntro; apply Hframe. }
    have Hpos : 0 < vm_raw fr (vm_input x a).
    { rewrite /vm_raw /vm_input /positional_count /=.
      destruct (bool_decide (is_Some (saved_pointer fr))); rewrite /encode_count /offset_bit; lia. }
    rewrite -object_resources_equiv.
    iApply (wp_vm_frame env dec get api p fr _ _ Hv with "Hapi").
    iIntros (f Hl) "Hlocals (Hf & Hr & Ht & Hu & _)".
    va_jump. iApply (wps_get_thread with "Hthread Hw Ht"). iIntros (Ht) "Ht Hw".
    wps_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hf"); first apply val_of_loc_n_length.
    iIntros (Hf) "Hf". wps_bind.
    iApply (wp_vm_get m runtime receiver target_owned address get f p fr name names x a w _
      Hl Htext with "Hlookup Hlocals Hf Hp Hargs Hw").
    iIntros (flag out mid Hfound Hflag) "Hout Hlocals Hp Hargs Hw".
    iApply (wps_store _ _ _ (IntOp i32) with "Hu"); first exact (val_to_Z_length _ _ _ Hflag).
    iIntros (Hu) "Hu". wps_bind. iApply wp_left_operand.
    destruct out as [[callable unbound]|e].
    - iDestruct "Hout" as (fn) "(Hf & #Hbounds & Htarget)".
      iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
      iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct (vm_after_receiver with "Hargs") as "#Hone".
      iDestruct ("Hpreserve" $! fr name names x a w callable unbound mid with
        "[] [] Hargs Hw") as %Hvalid; try done.
      iApply (wps_vm_adjust env dec get f p fr _ flag unbound _ Hl Hv Hpos Hflag
        with "Hone Hlocals Hu").
      iIntros (count Hcount) "Hlocals Hu".
      iApply (wps_vm_call m runtime receiver owned target_owned address env t dec get
        f p fr names x a fn callable unbound count mid _ Hl Hcount Hvalid
        with "Hlend Hcall Hdrop Hlocals Ht Hf Hr Hu Htarget Hargs Hw").
      iIntros (v) "Hargs Hpost". iFrame "Hp Hargs".
      iDestruct "Hpost" as (out after Hrun) "Hnew".
      iExists out, after. iFrame. iPureIntro.
      by exists (Returned (callable, unbound)), mid.
    - iDestruct "Hout" as (v Hnull) "Hf".
      iApply (wp_reference_load _ _ _ _ Hf Hnull with "Hf"). iIntros "Hf".
      iApply (wp_is_null _ _ Hnull). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      va_jump. iApply wps_return.
      iPoseProof (forget_reference _ _ _ Hf Hnull with "Hf") as "Hf".
      iPoseProof (forget_int _ _ _ _ Hu Hflag with "Hu") as "Hu".
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iPoseProof (va_forget _ p (values_pointer fr) _ _ (names_pointer fr) (proj1 Hl) Hv
        with "Hlocals") as "Hlocals".
      iFrame "Hlocals Hf Hr Ht Hu Hp Hargs".
      iExists (Raised e), mid. iSplit; first by iPureIntro; apply failed_lookup.
      iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Method.
