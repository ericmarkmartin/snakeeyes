From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo.
From SnakeEyes.Iris Require Import Contract TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Binding Observation Ssize.

(* The native adapter checks the target alignment and highest public slot. *)
Definition type_alignment := 16%Z.
Definition final_slot := 81%Z.
Definition within_object (p : loc) (offset : Z) v :=
  val_to_loc v = Some (p +ₗ offset) /\ (p +ₗ offset).2 <> 0.

Section Types.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable definition_ref : loc -> iProp Σ.

  Definition slot_api api :=
    slot_spec model runtime receiver pointer_result (λ v n, val_to_Z v i32 = Some n)
      final_slot (projected_binding (λ a, call_index api a.1 a.2) id).

  Definition module_api api :=
    module_spec model runtime receiver (borrowed_result live address)
      (projected_binding (call_ptr api) id).

  Definition by_def_api api :=
    by_def_spec model runtime receiver (borrowed_result live address) definition_ref
      (projected_binding (λ a, call_pair api a.1 a.2) id).

  Definition state_api api :=
    state_spec model runtime receiver pointer_result (projected_binding (call_ptr api) id).

  Definition data_api api :=
    data_spec model runtime receiver type_alignment within_object
      (projected_binding (λ a, call_pair api a.1 a.2) id).

  Definition size_api api :=
    size_spec model runtime receiver type_alignment (caesium_binding (call_ptr api) index_value).

  Definition modified_api api :=
    modify_spec model runtime receiver (projected_binding (call_ptr api) (λ _, tt)).

  Definition clear_api (api : loc) :=
    clear_spec model runtime (int_modulus u32)
      (caesium_binding (λ _, Call (Val api) []) (λ v n, val_to_Z v u32 = Some n)).

  Lemma wp_slot_empty api p v cls i w :
    usable model w cls -> val_to_Z v i32 = Some i -> 1 <= i <= final_slot ->
    slots model w cls i = None ->
    slot_api api -∗ receiver p cls -∗ runtime w None -∗
    WP call_index api p v {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ receiver p cls ∗ runtime w None }}.
  Proof.
    iIntros (Hcls Hi Hvalid Hempty) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! (p,v) (cls,i) w with "[] [$Hp] Hw") as "H"; try done.
    iApply (wp_wand with "H"). iIntros (r) "[[Hp _] H]".
    iDestruct "H" as (out after Hstep Hr) "Hw".
    destruct (empty_slot _ _ _ _ _ _ _ Hvalid Hempty Hstep) as [-> ->]. by iFrame.
  Qed.
End Types.
