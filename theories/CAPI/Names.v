From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Names.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Status Reference CString.

Section Names.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : name_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition decode_spec how (api : loc) : iProp Σ :=
    (□ ∀ q bytes w, cstring q bytes -∗ runtime w None -∗
      WP call_ptr api q {{ v, cstring q bytes ∗ object_post runtime owned_ref (decode_name model how bytes w) v }})%I.

  Definition named_spec (valid : W -> O -> Prop)
      (post : O -> list Z -> W -> val -> iProp Σ) (api : loc) : iProp Σ :=
    (□ ∀ p q x bytes w, ⌜valid w x⌝ -∗ receiver p x -∗ cstring q bytes -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ cstring q bytes ∗ post x bytes w v }})%I.

  Definition read_post kind x bytes w := object_post runtime owned_ref (read_name model kind x bytes w).
  Definition has_post kind policy x bytes w v : iProp Σ :=
    (∃ out after, ⌜named_presence model kind policy x bytes w out after⌝ ∗
      int_result runtime bool_code out after v)%I.
  Definition borrow_post x bytes w v : iProp Σ :=
    (∃ item after, ⌜dict_borrow model x bytes w item after⌝ ∗
      ⌜borrowed live address after item v⌝ ∗ runtime after None)%I.
  Definition write_post target value x bytes w v : iProp Σ :=
    (∃ out after, ⌜name_write model target x bytes value w out after⌝ ∗
      int_result runtime status_code out after v)%I.

  Definition set_name_spec target (api : loc) : iProp Σ :=
    (□ ∀ p q r x bytes value w, ⌜valid_target model target w x⌝ -∗
      receiver p x -∗ cstring q bytes -∗ receiver r value -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) r {{ v, receiver p x ∗ cstring q bytes ∗ receiver r value ∗
        write_post target (Some value) x bytes w v }})%I.

  Definition lookup_post target x bytes slot w status : iProp Σ :=
    (∃ out after (ptr : loc), ⌜name_lookup model target x bytes w out after⌝ ∗
      ⌜val_to_Z status i32 = Some (optional_status out)⌝ ∗ slot ↦ val_of_loc ptr ∗
      let '(value, err) := encode_result id None out in
      optional_ref owned_ref value (val_of_loc ptr) ∗ runtime after err)%I.

  Definition lookup_name_spec target (api : loc) : iProp Σ :=
    (□ ∀ p q slot x bytes w, ⌜valid_target model target w x⌝ -∗
      receiver p x -∗ cstring q bytes -∗ slot ↦|void*| -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) slot {{ v, receiver p x ∗ cstring q bytes ∗
        lookup_post target x bytes slot w v }})%I.
End Names.
