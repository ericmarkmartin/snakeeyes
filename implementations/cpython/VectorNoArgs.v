From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Methods Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Unary Stack Calls Reference VectorCount VectorCall.
From SnakeEyes.CPython Require Import Thread VectorCallCode CheckCallFrame
  VectorFields VectorBridge VectorExport VectorClients.
From SnakeEyes.Examples.Calls Require Import Code Proof.

Local Open Scope string_scope.

Definition noargs_body env := impl_PyObject_CallNoArgs (vc_dispatch env) (vc_get env).
Definition noargs_frame := VectorFrame NULL_loc (i2v 0 u64) NULL_loc 1 None.

Section NoArgs.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t : loc.

  (* This is the same call in two pure models. The vector model uses
     the positional list, the packed model uses absent tuple and dict. *)
  Definition noargs_agreement :=
    forall f w out after, call_function (methods m) f [] w out after ->
      invoke (calls m) (dispatch (calls m) w f) f None None w out after.

  Lemma direct_noargs f w out after :
    noargs_agreement -> direct m f (VectorArgs [] []) w out after ->
    apply_call (calls m) f None None w out after.
  Proof. intros Hagree [Hcall Hroute]. split; [by apply Hagree|done]. Qed.

  Theorem wp_PyObject_CallNoArgs api :
    noargs_agreement ->
    fntbl_entry api (noargs_body env) -∗ thread_get runtime (vc_get env) t -∗
    vector_tstate_spec m runtime receiver owned address t (vc_dispatch env) -∗
    noargs_spec (calls m) runtime receiver owned api.
  Proof.
    intros Hagree. iIntros "#Hapi #Hget #Hcall !>" (p f w) "Hp Hw".
    have Hready : ready m FunctionEntry w f None (VectorArgs [] []).
    { split; last done. by apply valid_without_names. }
    iAssert (arguments receiver address FunctionEntry noargs_frame None (VectorArgs [] []))
      with "[]" as "Hargs".
    { rewrite /arguments /=. iSplit; first by iPureIntro; repeat split. by iFrame. }
    iApply (wp_one_local "func" "tstate" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". va_jump.
    iApply (wps_get_thread with "Hget Hw Hb"). iIntros (Hb) "Hb Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext. iApply @wp_value.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof ("Hcall" $! p noargs_frame f None (VectorArgs [] []) w with "[] Hp Hargs Hw")
      as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hp & _ & Hpost)".
    iApply wps_return. iFrame "Ha Hb Hp".
    iDestruct "Hpost" as (out after Hrun) "Hnew". iExists out, after.
    iFrame. iPureIntro. by apply direct_noargs.
  Qed.

  Theorem wp_noargs_client client api tls resolve checker class :
    noargs_agreement ->
    fntbl_entry client (impl_client_noargs api) -∗ fntbl_entry api (noargs_body env) -∗
    vector_implementation m runtime receiver owned address env t tls resolve checker class -∗
    noargs_spec (calls m) runtime receiver owned client.
  Proof.
    iIntros (Hagree) "Hclient Hfn Hlib".
    iDestruct (wp_vector_implementation with "Hlib") as "[Hget Hcall]".
    iApply (wp_noargs with "Hclient"). by iApply (wp_PyObject_CallNoArgs api Hagree with "Hfn Hget Hcall").
  Qed.
End NoArgs.
