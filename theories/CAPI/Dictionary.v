From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Dictionary.
From SnakeEyes.CAPI Require Import Binary Ternary Reference.

Section Dictionary.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : dict_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable live : World -> Object -> Prop.
  Variable address : World -> Object -> loc.

  Definition dict_get_post policy p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after, ⌜dict_get model policy obj key w out after⌝ ∗
      let '(item, err) := encode_result id None out in
      ⌜borrowed live address after item v⌝ ∗ runtime after err)%I.

  Definition dict_get_spec policy (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜dictionary model w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ runtime w None -∗
      WP call_pair api p q {{ dict_get_post policy p q obj key w }})%I.

  Definition dict_owned_post obj key w out after v : iProp Σ :=
    (⌜lookup_value model obj key w out after⌝ ∗
      let '(item, err) := encode_result id None out in
      optional_ref owned_ref item v ∗ runtime after err)%I.

  Definition dict_ref_post p q slot obj key w status : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after (ptr : loc),
      ⌜val_to_Z status i32 = Some (optional_status out)⌝ ∗ slot ↦ val_of_loc ptr ∗
      dict_owned_post obj key w out after (val_of_loc ptr))%I.

  Definition dict_ref_spec (api : loc) : iProp Σ :=
    (□ ∀ p q slot obj key w, ⌜dictionary model w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ slot ↦|void*| -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) slot {{ dict_ref_post p q slot obj key w }})%I.
End Dictionary.
