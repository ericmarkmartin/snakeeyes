From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.CAPI Require Import Indexed Ternary Reference Status.

Inductive array_access := ListBorrow | ListStrong | TupleBorrow.
Definition family access :=
  match access with ListBorrow | ListStrong => ListPayload | TupleBorrow => TuplePayload end.

Section Array.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : array_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable live : World -> Object -> Prop.
  Variable address : World -> Object -> loc.

  (* The borrowed pointer is a fact about this world. It grants no strong
     reference that could outlive a later mutation of the container. *)
  Definition array_read_post access p items o w n v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜array_read model items w n out after⌝ ∗
      let '(item, err) := encode_result (@Some Object) None out in
      ⌜borrowed live address after item v⌝ ∗
      (if access is ListStrong then optional_ref owned_ref item v else emp) ∗
      runtime after err)%I.

  Definition array_read_spec access (api : loc) : iProp Σ :=
    (□ ∀ p i items o w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      ⌜contents model (family access) w o = Some items⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ array_read_post access p items o w n }})%I.

  Definition list_write_post (op : api_result unit Exception -> World -> Prop) p o v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜op out after⌝ ∗ int_result runtime status_code out after v)%I.

  Definition list_set_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q items o value w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      ⌜contents model ListPayload w o = Some items⌝ -∗
      receiver p o -∗ optional_ref owned_ref (Some value) (val_of_loc q) -∗ runtime w None -∗
      WP call_three api p i q {{ list_write_post (list_replace model o items w n value) p o }})%I.

  Definition list_insert_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q items o value w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      ⌜contents model ListPayload w o = Some items⌝ -∗
      receiver p o -∗ receiver q value -∗ runtime w None -∗
      WP call_three api p i q {{ v, receiver q value ∗
        list_write_post (array_insert model o items w n value) p o v }})%I.
End Array.
