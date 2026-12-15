From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Runtime Require Import Result MethodDef ModuleFunctions.
From SnakeEyes.Iris Require Import Contract ModuleFunctions.
From SnakeEyes.CAPI Require Import Binary MethodDef Binding Status Exception StatusCapture.

Definition add_call api (a : loc * loc) := call_pair api a.1 a.2.

Section Methods.
  Context `{!refinedcG Σ} {W O D Fn E : Type}.
  Variable m : method_model W O D Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Let methods := table N address code.

  (* The public function requires a real array even for zero methods.
     Each installed function may keep its method entry indefinitely. *)
  Definition add_api api :=
    spec m runtime receiver methods (int_binding status_code (add_call api)).

  Variable owned_error : loc -> E -> iProp Σ.

  Definition error_post p q x ds :=
    capture runtime owned_error (add_functions m x ds)
      (λ _ _, receiver p x ∗ methods q ds)%I.

  Lemma wp_error_calls api take p q x ds w :
    add_api api -∗ get_raised_spec runtime owned_error take -∗
    receiver p x -∗ methods q ds -∗ runtime w None -∗
    WP call_pair api p q {{ _, WP Call (Val take) [] {{ error_post p q x ds w }} }}.
  Proof.
    iIntros "#Hapi Htake Hp Hq Hw".
    iPoseProof ("Hapi" $! p q x ds w with "Hp Hq Hw") as "H".
    iApply (wp_capture runtime owned_error (add_functions m x ds)
      (λ _ _, receiver p x ∗ methods q ds)%I status_code (add_call api)
      (p,q) take w with "H Htake").
  Qed.
End Methods.
