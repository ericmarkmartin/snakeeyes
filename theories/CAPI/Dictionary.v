From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Dictionary.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Dictionary.
From SnakeEyes.CAPI Require Import Binary Ternary Reference Binding OptionalObject Keyed.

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
    (receiver p obj ∗ receiver q key ∗
      optional_result runtime owned_ref (lookup_value model obj key w) slot status)%I.

  Definition dict_ref_spec (api : loc) : iProp Σ :=
    (□ ∀ p q slot obj key w, ⌜dictionary model w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ slot ↦|void*| -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) slot {{ dict_ref_post p q slot obj key w }})%I.

  Theorem dict_get_spec_equiv policy api :
    dict_get_spec policy api ⊣⊢ Iris.Dictionary.get_spec model runtime receiver
      pointer_value live address policy (projected_binding (key_expr api) id).
  Proof.
    exact (borrow_keyed_equiv runtime receiver receiver (Iris.Dictionary.valid model)
      live address (dict_get model policy) api).
  Qed.

  Theorem dict_ref_spec_equiv api :
    dict_ref_spec api ⊣⊢ Iris.Dictionary.ref_spec model runtime receiver
      (optional_entry owned_ref api).
  Proof.
    exact (output_keyed_equiv runtime receiver owned_ref receiver (Iris.Dictionary.valid model)
      (lookup_value model) api).
  Qed.

  Lemma wp_promote_call get retain p q obj key w :
    dictionary model w obj ->
    dict_get_spec Checked get -∗ xnewref_spec runtime owned_ref live address retain -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair get p q {{ ptr, WP Call (Val retain) [Val ptr] {{ v,
      receiver p obj ∗ receiver q key ∗ ∃ out after, dict_owned_post obj key w out after v }} }}.
  Proof.
    iIntros (Hd) "Hget Hretain Hp Hq Hw".
    iEval (rewrite dict_get_spec_equiv) in "Hget".
    iPoseProof (promote_borrow with "Hretain") as "Hretain".
    iPoseProof (Iris.Dictionary.run_promote model runtime receiver owned_ref pointer_value
      live address (projected_binding (key_expr get) id) (promotion_entry retain)
      p q obj key w Hd with "Hget Hretain Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hout) "[Href Hw]". iExists out, after.
    rewrite /dict_owned_post. iSplit; first done. destruct out; iFrame; by rewrite optional_ref_equiv.
  Qed.
End Dictionary.
