From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Mutation.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Status Reference.

Section Mutation.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition status_post (action : api_result unit Exception -> World -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗ int_result runtime status_code out after v)%I.

  Variable writes : write_model World Object Exception.

  Definition set_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p k q obj key value w, ⌜write_allowed writes kind w obj key⌝ -∗
      receiver p obj -∗ receiver k key -∗ receiver q value -∗ runtime w None -∗
      WP call_three api p (val_of_loc k) q {{ v, receiver p obj ∗ receiver k key ∗ receiver q value ∗
        status_post (write_call writes kind obj key (Some value) w) v }})%I.

  Definition delete_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p k obj key w, ⌜write_allowed writes kind w obj key⌝ -∗
      receiver p obj -∗ receiver k key -∗ runtime w None -∗
      WP call_pair api p k {{ v, receiver p obj ∗ receiver k key ∗
        status_post (write_call writes kind obj key None w) v }})%I.

  Variable arrays : array_model World Object Exception.
  Variable sort_effect : Object -> World -> api_result unit Exception -> World -> Prop.

  Definition append_spec (api : loc) : iProp Σ :=
    (□ ∀ p q obj value items w, ⌜contents arrays ListPayload w obj = Some items⌝ -∗
      receiver p obj -∗ receiver q value -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p obj ∗ receiver q value ∗
        status_post (append_call arrays obj items w value) v }})%I.

  Definition order_spec op (api : loc) : iProp Σ :=
    (□ ∀ p obj items w, ⌜contents arrays ListPayload w obj = Some items⌝ -∗
      receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗
        status_post (order_call arrays sort_effect op obj items w) v }})%I.

  Variable tables : table_model World Object Exception.

  Definition key_post action p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜key_call tables action obj key w out after⌝ ∗ int_result runtime bool_code out after v)%I.

  Definition key_spec action (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜table_allowed tables action w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ runtime w None -∗
      WP call_pair api p q {{ key_post action p q obj key w }})%I.

  Definition set_add_spec (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜mutable_set tables w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p obj ∗ receiver q key ∗
        status_post (add_key tables obj key w) v }})%I.

  Definition set_clear_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w, ⌜mutable_set tables w obj⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
        ∃ after, ⌜empty_set tables obj w after⌝ ∗ runtime after None }})%I.

  Definition set_pop_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w, ⌜mutable_set tables w obj⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗ ∃ out after,
        ⌜pop_key tables obj w out after⌝ ∗ new_ref_result runtime owned_ref out after v }})%I.
End Mutation.
