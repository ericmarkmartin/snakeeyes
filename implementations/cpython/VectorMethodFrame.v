From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack VectorCall.
From SnakeEyes.CPython Require Import VectorCallCode VectorFields VectorDispatchFrame VectorExport.

Local Open Scope string_scope.

Definition vector_method_body env dec get :=
  impl_PyObject_VectorcallMethod dec get (vc_dispatch env) (vc_get env).

Record vector_method_frame := VectorMethodFrame {
  vm_base : vector_args_frame;
  vm_fn : loc;
  vm_result : loc;
  vm_thread : loc;
  vm_flag : loc
}.

Definition vm_layout f :=
  va_layout (vm_base f) /\ has_layout_loc (vm_fn f) void* /\
  has_layout_loc (vm_result f) void* /\ has_layout_loc (vm_thread f) void* /\
  has_layout_loc (vm_flag f) (it_layout i32).

Definition vm_blocks env dec get f :=
  va_blocks (vector_method_body env dec get) (vm_base f)
    [vm_fn f; vm_result f; vm_thread f; vm_flag f].

Section Frame.
  Context `{!refinedcG Σ}.

  Definition vm_args frame p fr :=
    va_args (vm_base frame) p (values_pointer fr) (nargsf fr) (names_pointer fr).

  Definition vm_locals f : iProp Σ :=
    (vm_fn f ↦|void*| ∗ vm_result f ↦|void*| ∗ vm_thread f ↦|void*| ∗
      vm_flag f ↦|it_layout i32| ∗ emp)%I.

  Definition vm_post f (Φ : val -> iProp Σ) v :=
    (va_space (vm_base f) ∗ vm_locals f ∗ Φ v)%I.

  Lemma wp_vm_frame env dec get api p fr raw (Φ : val -> iProp Σ) :
    val_to_Z (nargsf fr) u64 = Some raw ->
    fntbl_entry api (vector_method_body env dec get) -∗
    (∀ f, ⌜vm_layout f⌝ -∗ vm_args f p fr -∗ vm_locals f -∗
      WPs Goto "#0" {{ vm_blocks env dec get f, vm_post f Φ }}) -∗
    WP invoke_vector api (p, fr) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_va_frame "name" (vector_method_body env dec get) _ _ _ _ _ _ _
      ltac:(done) ltac:(done) Hv with "Hfn").
    iIntros (frame ls Hl) "Hargs Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct ls as [|fn [|res [|t [|u [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hfn & Hr & Ht & Hu & _)".
    iDestruct (heap_mapsto_layout_has_layout with "Hfn") as %Hfn.
    iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
    iDestruct (heap_mapsto_layout_has_layout with "Ht") as %Ht.
    iDestruct (heap_mapsto_layout_has_layout with "Hu") as %Hu.
    set f := VectorMethodFrame frame fn res t u.
    iApply ("Hbody" $! f with "[] Hargs [$Hfn $Hr $Ht $Hu]").
    iPureIntro. by split; [done|repeat split].
  Qed.
End Frame.
