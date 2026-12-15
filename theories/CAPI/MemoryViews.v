From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BufferLayout BufferAccess MemoryViews.
From SnakeEyes.Iris Require Import Contract MemoryViews.
From SnakeEyes.CAPI Require Import Unary Binding ObjectCall Ssize CString BufferLayout.
Require SnakeEyes.CAPI.TypeSpec.

Definition three_args (api : loc) (arg : loc * val * val) :=
  Call (Val api) [Val arg.1.1; Val arg.1.2; Val arg.2].
Definition mode_value v how := int_value v (mode_number how).

Section Views.
  Context `{!refinedcG Σ} {W O B K T E G : Type}.
  Variable m : view_model W O B K T E G.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable start : B -> loc.
  Variable storage : buffer B -> iProp Σ.
  Variable claim : G -> buffer B -> iProp Σ.

  Definition object_api (api : loc) :=
    object_spec m runtime receiver (object_binding owned (call_ptr api)).

  Definition contiguous_api (api : loc) :=
    contiguous_spec m runtime receiver mode_value order_value
      (object_binding owned (three_args api)).

  Definition memory_api (api : loc) :=
    memory_spec m runtime mode_value index_value (λ p base, p.2 ≠ 0 ∧ p = start base)
      storage claim (object_binding owned (three_args api)).

  (* The descriptor and its arrays are available to the caller on both
     exits. The format string and the data remain on loan on success.
     The value of .obj is ignored and confers no ownership. *)
  Variable fmt : buffer B -> loc * Qp.

  Definition descriptor (p : loc) (arg : option (buffer B)) : iProp Σ :=
    match arg with
    | None => (loc_in_bounds p 80 ∗ pointer_cell p NULL_loc)%I
    | Some b =>
        let g := BufferAccess.layout b in
        (⌜(start (base_id b)).2 ≠ 0 ∧
          (strides g = None -> fill_allowed (max_int ssize_t) c_order
                                 (item_bytes g) (option_list (shape g)))⌝ ∗
         geometry_fields p (start (base_id b)) g ∗
         TypeSpec.integer_field (p +ₗ 32) i32 (bool_to_Z (readonly b)) ∗
         pointer_cell (p +ₗ 40) (fmt b).1 ∗
         ∃ owner internal, pointer_cell (p +ₗ 8) owner ∗ pointer_cell (p +ₗ 72) internal)%I
    end.

  Definition backing_loan (b : buffer B) : iProp Σ :=
    (storage b ∗ optional_cstring_fraction (fmt b) (format_bytes b))%I.

  Definition buffer_api (api : loc) :=
    buffer_spec m runtime descriptor backing_loan claim (object_binding owned (call_ptr api)).
End Views.
