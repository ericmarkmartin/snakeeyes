From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PathHooks.
From SnakeEyes.CAPI Require Import Unary Reference Exception Discard ObjectCall PathHooks.
From SnakeEyes.Examples.PathHooks Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : hook_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    importer_api m runtime receiver owned api -∗ importer_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p path w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Corollary wp_negative_hit client api p path w :
    stable_hit m path w (none_object m) ->
    fntbl_entry client (impl_client_get api) -∗
    importer_api m runtime receiver owned api -∗ receiver p path -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p path ∗
      optional_ref owned (Some (none_object m)) v ∗ runtime w None }}.
  Proof.
    iIntros (Hhit) "Hfn Hapi Hp Hw".
    iPoseProof (wp_get with "Hfn Hapi") as "H".
    by iApply (wp_cached _ _ _ _ _ _ _ _ _ Hhit with "H Hp Hw").
  Qed.

  Definition result_at path w item err mid :=
    exists out, get_importer m path w out mid /\ encode_result (@Some O) None out = (item,err).

  Lemma wp_prime client get drop check p path w :
    fntbl_entry client (impl_client_prime check get drop) -∗
    importer_api m runtime receiver owned get -∗ decref_spec runtime owned (release m) drop -∗
    occurred_spec runtime exception_type check -∗ receiver p path -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p path ∗ ∃ item err mid after,
      ⌜result_at path w item err mid⌝ ∗ ⌜drop_effect (release m) item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros "Hfn Hget Hdrop Hcheck Hp Hw".
    iApply (wp_discard runtime receiver owned (release m) exception_type (result_at path w)
      client check get drop p path with "Hfn Hdrop Hcheck").
    iEval (rewrite /importer_api /Iris.PathHooks.importer_spec -object_call_equiv) in "Hget".
    iDestruct "Hget" as "#Hget".
    iApply (wp_wand with "(Hget Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out mid Hout) "Hresult". rewrite /new_ref_result.
    destruct (encode_result (@Some O) None out) as [item err] eqn:Hencoded.
    iExists item, err, mid. iFrame. iPureIntro. exists out. auto.
  Qed.
End Clients.
