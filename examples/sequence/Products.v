From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Operators Construction Sequence SequenceStorage
  SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Contract SequenceDispatch.
Require SnakeEyes.Iris.Sequence.
From SnakeEyes.CAPI Require Import Reference Binary Indexed Binding ObjectCall Keyed Ssize Sequence.
From SnakeEyes.Examples.Sequence Require Import Code Proof.

Section Products.
  Context `{!refinedcG Σ, Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable empty_tuple : Id.
  Variable other : sequence_ops (sequence_world Id) Id E.
  Variable runtime : sequence_world Id -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> Id -> iProp Σ.
  Local Notation limit := (max_int ssize_t).
  Local Notation ops := (product_ops effects limit empty_tuple other).
  Local Notation repeat_api := (SnakeEyes.CAPI.Sequence.repeat_spec ops runtime receiver owned_ref).

  Definition repeat_client how api :=
    match how with Ordinary => impl_client_repeat api | InPlace => impl_client_irepeat api end.
  Definition concat_client how api :=
    match how with Ordinary => impl_client_concat api | InPlace => impl_client_iconcat api end.

  Lemma wp_repeat_binding how client api :
    fntbl_entry client (repeat_client how api) -∗ repeat_api how api -∗
    Iris.Sequence.repeat_spec runtime receiver index_value ops how
      (object_binding owned_ref (index_call client)).
  Proof.
    rewrite -repeat_spec_equiv. iIntros "#Hfn #Hapi !>" (p i x n w Hi) "Hp Hw".
    iApply (wp_repeat_client ops runtime receiver owned_ref how client api p i n x w Hi with "Hfn Hapi Hp Hw").
  Qed.

  Lemma wp_concat_binding how client api :
    fntbl_entry client (concat_client how api) -∗ concat_spec ops runtime receiver owned_ref how api -∗
    Iris.Sequence.concat_spec runtime receiver ops how (object_binding owned_ref (key_expr client)).
  Proof.
    rewrite -concat_spec_equiv. iIntros "#Hfn #Hapi !>" (p q x y w) "Hp Hq Hw".
    iApply (wp_concat_client with "Hfn Hapi Hp Hq Hw").
  Qed.

  Lemma wp_tuple_once how client api p i x w items :
    index_value i 1 -> exact_values effects w TuplePayload x items ->
    fntbl_entry client (repeat_client how api) -∗ repeat_api how api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗
      runtime w None }}.
  Proof.
    iIntros (Hi Hx) "Hfn Hapi Hp Hw".
    iPoseProof (wp_repeat_binding how client api with "Hfn Hapi") as "Hclient".
    iPoseProof (run_tuple_once effects limit empty_tuple other runtime receiver index_value how
      (object_binding owned_ref (index_call client)) p i x w items Hi Hx
      with "Hclient Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & $ & $)". by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_tuple_left_empty how client api p q x y w items :
    exact_values effects w TuplePayload x [] -> exact_values effects w TuplePayload y items ->
    fntbl_entry client (concat_client how api) -∗ concat_spec ops runtime receiver owned_ref how api -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q y ∗
      optional_ref owned_ref (Some y) v ∗ runtime w None }}.
  Proof.
    iIntros (Hx Hy) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_concat_binding how client api with "Hfn Hapi") as "Hclient".
    iPoseProof (run_tuple_left_empty effects limit empty_tuple other runtime receiver how
      (object_binding owned_ref (key_expr client)) p q x y w items Hx Hy
      with "Hclient Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & $ & $ & $)". by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_repeat_clear client api p i x w header items n :
    index_value i n -> n <= 0 -> payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry client (impl_client_irepeat api) -∗ repeat_api InPlace api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗
      ∃ after,
        ⌜drain_items effects (rev items) (put_payload w x header (Published ListPayload [])) after⌝ ∗
        runtime after None }}.
  Proof.
    iIntros (Hi Hn Hrow Hcls) "Hfn Hapi Hp Hw".
    iPoseProof (wp_repeat_binding InPlace client api with "Hfn Hapi") as "Hclient".
    iPoseProof (run_repeat_clear effects limit empty_tuple other runtime receiver index_value
      (object_binding owned_ref (index_call client)) p i x w header items n Hi Hn Hrow Hcls
      with "Hclient Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & $ & $)". by rewrite optional_ref_equiv.
  Qed.

  Lemma wp_list_overflow client api p i x w items n :
    index_value i n -> exact_values effects w ListPayload x items ->
    limit < Z.max n 0 * Z.of_nat (length items) ->
    fntbl_entry client (impl_client_repeat api) -∗ repeat_api Ordinary api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ optional_ref owned_ref None v ∗
      ∃ e after, ⌜on_build_error effects AllocationFailed w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hx Hlarge) "Hfn Hapi Hp Hw".
    iPoseProof (wp_repeat_binding Ordinary client api with "Hfn Hapi") as "Hclient".
    iPoseProof (run_list_overflow effects limit empty_tuple other runtime receiver index_value
      (object_binding owned_ref (index_call client)) p i x w items n Hi Hx Hlarge
      with "Hclient Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & Hafter)".
    iDestruct "Hafter" as (e after [-> Herror]) "Hw".
    rewrite optional_ref_equiv. iFrame "Href". iExists e, after. by iFrame.
  Qed.
End Products.
