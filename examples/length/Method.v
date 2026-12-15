From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects.
From SnakeEyes.Iris Require Import Ownership Size Attributes.
From SnakeEyes.CAPI Require Import Unary Size.
From SnakeEyes.Examples.Length Require Import Code Proof.

Section Method.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ}.
  Context {W E : Type}.
  Variable objects : W -> object_heap Id.
  Variable ancestors : W -> Id -> list Id.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable invoke : Id -> Id -> W ->
    api_result (length_value (max_int ssize_t)) E -> W -> Prop.
  Variable γ : object_names.
  Variable exception_object : E -> Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Let runtime := graph_runtime objects γ exception_object rest.

  (* No premise about an attribute with the same name on x. *)
  Theorem wp_client_class_length client size p x w q r d c method n :
    attributes c !! length_name = Some method ->
    (forall out after, invoke method x w out after -> out = Returned n /\ after = w) ->
    fntbl_entry client (impl_client_length size) -∗
    size_spec (length_method objects ancestors) missing invoke runtime receiver size -∗
    object_fact γ x q d -∗ object_fact γ (class_id d) r c -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗
      object_fact γ x q d ∗ object_fact γ (class_id d) r c ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hfield Hmethod) "Hfn Hsize Hx Hc Hp Hw".
    iApply (wp_client_length with "Hfn"). iEval (rewrite size_spec_equiv) in "Hsize".
    iPoseProof (run_class_length objects ancestors (max_int ssize_t) missing invoke
      γ exception_object rest receiver (size_binding size) p x w q r d c method n
      Hfield Hmethod with "Hsize Hx Hc Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hr) "(-> & $ & $ & $ & $)". done.
  Qed.
End Method.
