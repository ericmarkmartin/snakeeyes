From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Weakrefs.
From SnakeEyes.CAPI Require Import Unary Binary Reference.

Section Weakrefs.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : weak_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition weak_new_spec k (api : loc) : iProp Σ :=
    (□ ∀ p q obj raw cb w, ⌜callback_input model w raw cb⌝ -∗
      receiver p obj -∗ live_argument receiver q raw -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p obj ∗ live_argument receiver q raw ∗
        object_post runtime owned_ref (make_weak model k obj cb w) v }})%I.

  Definition weak_borrow_spec (api : loc) : iProp Σ :=
    (□ ∀ p ref w, receiver p ref -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p ref ∗ ∃ out after, ⌜read_weak model BorrowTarget ref w out after⌝ ∗
        let '(obj, err) := encode_result (legacy_value model) None out in
        ⌜borrowed live address after obj v⌝ ∗ runtime after err }})%I.

  (* The API guarantees an initialized output only on success and death.
     The binding may leave the slot untouched on an invalid input. *)
  Definition weak_slot slot (out : api_result (option O) E) after : iProp Σ :=
    match out with
    | Returned obj => (∃ ptr, slot ↦ val_of_loc ptr ∗ optional_ref owned_ref obj (val_of_loc ptr) ∗
                                runtime after None)%I
    | Raised e => (slot ↦|void*| ∗ runtime after (Some e))%I
    end.

  Definition weak_get_spec (api : loc) : iProp Σ :=
    (□ ∀ p slot ref w, receiver p ref -∗ slot ↦|void*| -∗ runtime w None -∗
      WP call_pair api p slot {{ v, receiver p ref ∗ ∃ out after,
        ⌜read_weak model AcquireTarget ref w out after⌝ ∗
        ⌜val_to_Z v i32 = Some (optional_status out)⌝ ∗ weak_slot slot out after }})%I.

  Variable cleanup : cleanup_model W O E.
  (* Only a deallocator may use this rule. A live receiver is insufficient. *)
  Variable deallocating cleared : loc -> O -> iProp Σ.

  Definition weak_clear_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w err, deallocating p obj -∗ runtime w err -∗ WP call_ptr api p
      {{ _, cleared p obj ∗ ∃ after, ⌜clear_weakrefs cleanup obj w after⌝ ∗ runtime after err }})%I.
End Weakrefs.
