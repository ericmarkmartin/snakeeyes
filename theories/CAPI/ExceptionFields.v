From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields.
From SnakeEyes.CAPI Require Import Unary Binary Reference Status.

Section Fields.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  (* A const char * loan includes the terminator. Return the fraction to
     recover the runtime before a call that could invalidate the pointer. *)
  Definition borrowed_name w err cls v : iProp Σ :=
    (∃ (ptr : loc) (bytes : list byte) (q : Qp),
      ⌜val_to_loc v = Some ptr /\ ptr.2 <> 0 /\ (q < 1)%Qp /\
        byte_val <$> bytes = type_name model w cls /\ byte0 ∉ bytes⌝ ∗
      let data := (fun b => MByte b None) <$> (bytes ++ [byte0]) in
      ptr ↦{q} data ∗ (ptr ↦{q} data -∗ runtime w err))%I.

  Definition name_spec (api : loc) : iProp Σ :=
    (□ ∀ p cls w err, ⌜class_valid (view model) w cls⌝ -∗ receiver p cls -∗ runtime w err -∗
      WP call_ptr api p {{ v, receiver p cls ∗ borrowed_name w err cls v }})%I.

  (* Missing optional fields return NULL without setting an exception.
     An actual Python None in the field still supplies a strong reference. *)
  Definition getter_spec f (api : loc) : iProp Σ :=
    (□ ∀ p x e w err, ⌜instance_of (view model) w x = Some e⌝ -∗
      receiver p x -∗ runtime w err -∗ WP call_ptr api p {{ v,
        receiver p x ∗ optional_ref owned_ref (stored model f w e) v ∗ runtime w err }})%I.

  Definition set_args_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x e value w err, ⌜instance_of (view model) w x = Some e⌝ -∗
      receiver p x -∗ live_argument receiver q (Some value) -∗ runtime w err -∗
      WP call_pair api p q {{ _, receiver p x ∗ live_argument receiver q (Some value) ∗
        ∃ after, ⌜replace model Args e (Some value) w err after⌝ ∗ runtime after err }})%I.

  (* Accept the raw pointer returned by a getter, including either NULL
     representation. The setter consumes the reference on a non-null input. *)
  Definition set_link_spec which (api : loc) : iProp Σ :=
    (□ ∀ p v x e value w err, ⌜instance_of (view model) w x = Some e⌝ -∗
      receiver p x -∗ optional_ref owned_ref value v -∗ runtime w err -∗
      WP Call (Val api) [Val p; Val v] {{ _, receiver p x ∗
        ∃ after, ⌜replace model (Link which) e value w err after⌝ ∗ runtime after err }})%I.

  Definition set_trace_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x e value w, ⌜instance_of (view model) w x = Some e⌝ -∗
      receiver p x -∗ live_argument receiver q value -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ live_argument receiver q value ∗
        ∃ out after, ⌜set_trace model e w value out after⌝ ∗ int_result runtime status_code out after v }})%I.
End Fields.
