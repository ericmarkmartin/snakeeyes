From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Attributes.
From SnakeEyes.Iris Require Import Contract ObjectCall Attributes.
From SnakeEyes.CAPI Require Import Reference Binary Ternary Binding ObjectCall Status.

Section Attributes.
  Context `{!refinedcG Σ, Countable Id}.
  Context {W E Slot : Type}.
  Variable model : attribute_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> Id -> iProp Σ.

  Definition generic_get_spec (api : loc) :=
    read_spec model runtime receiver
      (object_binding owned_ref (λ a, call_pair api a.1 a.2)).

  Definition generic_set_spec (api : loc) :=
    write_spec model runtime receiver (live_argument receiver)
      (int_binding status_code (λ a, call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Lemma wp_generic_get api p q x name w :
    generic_get_spec api -∗ receiver p x -∗ receiver q name -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p x ∗ receiver q name ∗
      object_post runtime owned_ref (generic_get model x name w) v }}.
  Proof.
    iIntros "#Hapi Hp Hq Hw". iPoseProof ("Hapi" with "Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & $ & H)".
    iDestruct "H" as (after Hout) "Hw". rewrite object_post_equiv.
    iExists out, after. rewrite -result_reference_equiv. by iFrame.
  Qed.

  Lemma wp_generic_set api p k q x name value w :
    ~ is_class (graph model w) x ->
    generic_set_spec api -∗ receiver p x -∗ receiver k name -∗
    live_argument receiver q value -∗ runtime w None -∗
    WP call_three api p (val_of_loc k) q {{ v, receiver p x ∗ receiver k name ∗
      live_argument receiver q value ∗ status_post runtime (generic_set model x name value w) v }}.
  Proof.
    iIntros (Hx) "#Hapi Hp Hk Hq Hw".
    iPoseProof ("Hapi" $! p k q x name value w with "[] Hp Hk Hq Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hcode) "($ & $ & $ & H)".
    iDestruct "H" as (after Hout) "Hw".
    iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.

  Variable dictionaries : dictionary_model W Id E.

  (* Direct calls use a null context. The binding separately checks
     where direct replacement is valid, including receiver layout. *)
  Definition get_dict_spec (api : loc) :=
    dict_read_spec runtime receiver dictionaries
      (object_binding owned_ref (λ p, call_pair api p NULL_loc)).

  Definition set_dict_spec (api : loc) :=
    dict_write_spec runtime receiver (live_argument receiver) dictionaries
      (int_binding status_code (λ a, call_three api a.1 (val_of_loc a.2) NULL_loc)).

  Lemma wp_get_dict api p x w :
    get_dict_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_pair api p NULL_loc {{ v, receiver p x ∗
      object_post runtime owned_ref (generic_get_dict dictionaries x w) v }}.
  Proof.
    iIntros "H Hp Hw".
    iEval (rewrite /get_dict_spec /dict_read_spec -object_call_equiv) in "H".
    iApply ("H" with "Hp Hw").
  Qed.

  Lemma wp_set_dict api p q x value w :
    replace_allowed dictionaries w x ->
    set_dict_spec api -∗ receiver p x -∗ live_argument receiver q value -∗ runtime w None -∗
    WP call_three api p (val_of_loc q) NULL_loc {{ v, receiver p x ∗ live_argument receiver q value ∗
      status_post runtime (generic_set_dict dictionaries x value w) v }}.
  Proof.
    iIntros (Hx) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q x value w with "[] Hp Hq Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hcode) "($ & $ & H)".
    iDestruct "H" as (after Hout) "Hw".
    iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.
End Attributes.
