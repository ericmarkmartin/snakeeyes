From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
Require SnakeEyes.Iris.Array.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary Reference Status Ssize Binding OptionalObject Keyed.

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

  Definition strong_access access := if access is ListStrong then true else false.
  Definition array_read_call api (a : loc * val) := call_index api a.1 a.2.
  Definition array_write_call api (a : loc * val * loc) := call_three api a.1.1 a.1.2 a.2.
  Definition array_retained item (q : loc) :=
    Iris.Reference.optional_owned pointer_value owned_ref item (val_of_loc q).

  Theorem array_read_spec_equiv access api :
    array_read_spec access api ⊣⊢ Iris.Array.read_spec model runtime receiver owned_ref
      index_value pointer_value live address (family access) (strong_access access)
      (projected_binding (array_read_call api) id).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i items x w n Hi Hitems) "Hp Hw";
      iPoseProof ("Hapi" $! p i items x w n with "[//] [//] Hp Hw") as "H";
      iApply (wp_wand with "H"); iIntros (v) "[$ H]".
    - iDestruct "H" as (out after Hread) "H". iExists out, after. iSplit; first done.
      destruct out. all: iDestruct "H" as "(%Hb & Ho & Hw)"; iFrame "Hw";
        rewrite /Iris.Array.read_result; iSplit; [by iPureIntro; apply borrowed_equiv|by destruct access].
    - iDestruct "H" as (out after Hread) "[[%Hb Ho] Hw]". iExists out, after. iSplit; first done.
      destruct out. all: iFrame "Hw"; iSplit; [by iPureIntro; apply borrowed_equiv|by destruct access].
  Qed.

  Theorem list_set_spec_equiv api :
    list_set_spec api ⊣⊢ Iris.Array.list_set_spec model runtime receiver index_value array_retained
      (int_binding status_code (array_write_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i q items x y w n Hi Hitems) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p i q items x y w n with "[//] [//] Hp Hq Hw") as "H".
    - by rewrite -int_effect_equiv.
    - by iEval (rewrite -int_effect_equiv) in "H".
  Qed.

  Theorem list_insert_spec_equiv api :
    list_insert_spec api ⊣⊢ Iris.Array.list_insert_spec model runtime receiver index_value
      (int_binding status_code (array_write_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i q items x y w n Hi Hitems) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p i q items x y w n with "[//] [//] Hp Hq Hw") as "H".
    - rewrite -int_effect_equiv. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -int_effect_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_read_hit access api p i items x w n y :
    index_value i n -> contents model (family access) w x = Some items ->
    at_index items n = Some y -> array_read_spec access api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index api p i {{ v, receiver p x ∗ ⌜borrowed live address w (Some y) v⌝ ∗
      (if access is ListStrong then optional_ref owned_ref (Some y) v else emp) ∗
      runtime w None }}.
  Proof.
    iIntros (Hi Hitems Hhit) "Hapi Hp Hw". iEval (rewrite array_read_spec_equiv) in "Hapi".
    iPoseProof (Iris.Array.run_hit model runtime receiver owned_ref index_value pointer_value
      live address (family access) (strong_access access) (projected_binding (array_read_call api) id)
      p i items x w n y Hi Hitems Hhit with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [%Hb Ho] & $)".
    iSplit; first by iPureIntro; apply borrowed_equiv. by destruct access.
  Qed.

  Lemma wp_tuple_promote get retain p i items x w n :
    index_value i n -> contents model TuplePayload w x = Some items ->
    array_read_spec TupleBorrow get -∗ xnewref_spec runtime owned_ref live address retain -∗
    receiver p x -∗ runtime w None -∗
    WP call_index get p i {{ ptr, WP Call (Val retain) [Val ptr] {{ v,
      receiver p x ∗ object_post runtime owned_ref (array_read model items w n) v }} }}.
  Proof.
    iIntros (Hi Hitems) "Hget Hretain Hp Hw".
    iEval (rewrite array_read_spec_equiv) in "Hget".
    iPoseProof (promote_borrow with "Hretain") as "Hretain".
    iPoseProof (Iris.Array.run_promote model runtime receiver owned_ref index_value pointer_value
      live address TuplePayload (projected_binding (array_read_call get) id) (promotion_entry retain)
      p i items x w n Hi Hitems with "Hget Hretain Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.

  Lemma wp_retain_set inc set p i q items x y w n :
    index_value i n -> contents model ListPayload w x = Some items ->
    incref_spec runtime receiver owned_ref inc -∗ list_set_spec set -∗
    receiver p x -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_ptr inc q {{ _, WP call_three set p i q {{ v, live_argument receiver q (Some y) ∗
      list_write_post (list_replace model x items w n y) p x v }} }}.
  Proof.
    iIntros (Hi Hitems) "Hinc Hset Hp Hq Hw".
    iEval (rewrite incref_spec_equiv) in "Hinc".
    iEval (rewrite list_set_spec_equiv) in "Hset".
    iPoseProof (Iris.Array.run_retain_set model runtime receiver index_value (live_argument receiver)
      array_retained (projected_binding (call_ptr inc) (λ _, tt))
      (int_binding status_code (array_write_call set)) p i q items x y w n Hi Hitems
      with "Hinc Hset Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iEval (rewrite -int_effect_equiv) in "H".
    iApply (wp_wand with "H"). iIntros (s) "[[$ $] $]".
  Qed.
End Array.
