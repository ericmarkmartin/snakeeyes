From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Collections.
From SnakeEyes.Iris Require Import Contract ObjectCall CollectionCall.
Require SnakeEyes.Iris.Collections.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall CollectionCall.

Section Collections.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : collection_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition collect_spec op (api : loc) : iProp Σ :=
    (□ ∀ p obj w, ⌜allowed model op w obj⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗ object_post runtime owned_ref (collect_call model op obj w) v }})%I.

  Definition dict_new_spec (api : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP Call (Val api) [] {{ object_post runtime owned_ref (dict_new_call model w) }})%I.

  Definition dict_clear_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w pairs, ⌜entries model w obj = Some pairs⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ _, receiver p obj ∗ ∃ after,
        ⌜clear_dict model obj w after⌝ ∗ runtime after None }})%I.

  Definition set_new_spec frozen (api : loc) : iProp Σ :=
    (□ ∀ p input w, live_argument receiver p input -∗ runtime w None -∗
      WP call_ptr api p {{ v, live_argument receiver p input ∗
        object_post runtime owned_ref (set_call model frozen input w) v }})%I.

  Theorem collect_spec_equiv op api :
    collect_spec op api ⊣⊢ Iris.Collections.collect_spec model runtime receiver op
      (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (collection_spec_equiv runtime receiver owned_ref (allowed model op)
      (collect_call model op) api).
  Qed.

  Definition make_dict (api : loc) (_ : unit) := Call (Val api) [].

  Theorem dict_new_spec_equiv api :
    dict_new_spec api ⊣⊢ Iris.Collections.dict_new_spec model runtime
      (object_binding owned_ref (make_dict api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (w) "Hw".
    - rewrite -object_effect_equiv. by iApply "Hapi".
    - iPoseProof ("Hapi" with "Hw") as "H". by iEval (rewrite -object_effect_equiv) in "H".
  Qed.

  Definition clear_entry api : binding Σ loc unit :=
    projected_binding (call_ptr api) (λ _, tt).

  Theorem dict_clear_spec_equiv api :
    dict_clear_spec api ⊣⊢ Iris.Collections.dict_clear_spec model runtime receiver (clear_entry api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p x w [pairs Hentries]) "Hp Hw".
      by iApply ("Hapi" $! p x w pairs with "[//] Hp Hw").
    - iIntros "#Hapi !>" (p x w pairs Hentries) "Hp Hw".
      iApply ("Hapi" with "[] Hp Hw"). iPureIntro. by exists pairs.
  Qed.

  Theorem set_new_spec_equiv frozen api :
    set_new_spec frozen api ⊣⊢ Iris.Collections.set_new_spec model runtime (live_argument receiver)
      frozen (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (object_call_equiv runtime (live_argument receiver) owned_ref (call_ptr api)
      (set_call model frozen)).
  Qed.

  Lemma wp_reuse_tuple api p x w :
    exact_array model TuplePayload w x = true ->
    collect_spec SequenceTuple api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hapi Hp Hw". iEval (rewrite collect_spec_equiv) in "Hapi".
    iPoseProof (Iris.Collections.run_reuse_tuple model runtime receiver
      (object_binding owned_ref (call_ptr api)) p x w Hexact with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & %Heq & $ & $)". subst out.
    by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_mapping_exact what api p x w :
    exact_dict model w x = true ->
    collect_spec (Project Mapping what) api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗
      object_post runtime owned_ref (collect_call model (Project Dict what) x w) v }}.
  Proof.
    iIntros (Hexact) "Hapi Hp Hw". iEval (rewrite collect_spec_equiv) in "Hapi".
    iPoseProof (Iris.Collections.run_mapping_exact model runtime receiver what
      (object_binding owned_ref (call_ptr api)) p x w Hexact with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hout) "[$ Hw]".
    rewrite object_post_equiv. iExists out, after. iSplit; first done.
    rewrite -result_reference_equiv. by iFrame.
  Qed.

  Lemma wp_clear_lookup what clear keys p x w pairs :
    entries model w x = Some pairs ->
    dict_clear_spec clear -∗ collect_spec (Project Mapping what) keys -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr clear p {{ _, WP call_ptr keys p {{ v, receiver p x ∗ object_post runtime owned_ref
      (cleared (collect_call model (Project Mapping what)) (clear_dict model) x w) v }} }}.
  Proof.
    iIntros (Hentries) "Hclear Hkeys Hp Hw".
    iEval (rewrite dict_clear_spec_equiv) in "Hclear".
    iEval (rewrite collect_spec_equiv) in "Hkeys".
    iApply (wp_after_clear runtime receiver owned_ref (allowed model (Project Mapping what))
      (collect_call model (Project Mapping what)) (Iris.Collections.dictionary model)
      (clear_dict model) (clear_entry clear) keys p x w with "Hclear Hkeys Hp Hw").
    - by exists pairs.
    - done.
  Qed.
End Collections.
