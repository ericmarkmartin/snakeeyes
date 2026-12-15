From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Mutation
  DictStorage IdentityTable DictStorageUpdate.
From SnakeEyes.Iris Require Import WriteThenDelete.
From SnakeEyes.CAPI Require Import Binary Ternary Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

(* These are client proofs against the identity-table specialization
   of the same contracts realized in Iris/DictStorageUpdate.v.
   A concrete C runtime still needs its own ABI refinement. *)
Section Storage.
  Context `{!refinedcG Σ, Countable Id} {maximum : Z}.
  Variable runtime : dictionary_world Id -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable target exc : Id.
  Variable common : hash_value maximum.
  Local Notation model := (writes target exc common).
  Local Notation valid := (allowed target).
  Local Notation put := (set_spec runtime receiver model DictWrite).
  Local Notation remove := (delete_spec runtime receiver model DictWrite).

  Lemma wp_install client api p k q x key value w :
    valid w x ->
    fntbl_entry client (impl_client_dict_set api) -∗ put api -∗
    receiver p x -∗ receiver k key -∗ receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ v,
      receiver p x ∗ receiver k key ∗ receiver q value ∗
      int_result runtime status_code (Returned tt) (result_world w x key (Some value)) v }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Hp Hk Hq Hw".
    iPoseProof (wp_set_client runtime receiver model DictWrite client api
      p k q x key value w Hvalid with "Hfn Hapi Hp Hk Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out after Hout) "Hv".
    by apply (write_exact target exc common _ _ _ _) in Hout as [-> ->].
  Qed.

  Lemma wp_erase client api p k x key w :
    valid w x ->
    fntbl_entry client (impl_client_dict_delete api) -∗ remove api -∗
    receiver p x -∗ receiver k key -∗ runtime w None -∗
    WP call_pair client p k {{ v, receiver p x ∗ receiver k key ∗
      int_result runtime status_code (response exc w x key None)
        (result_world w x key None) v }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Hp Hk Hw".
    iPoseProof (wp_delete_client runtime receiver model DictWrite client api
      p k x key w Hvalid with "Hfn Hapi Hp Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hout) "Hv".
    by apply (write_exact target exc common _ _ _ _) in Hout as [-> ->].
  Qed.

  Lemma wp_install_remove client setter deleter p k q x key value w :
    valid w x ->
    fntbl_entry client (impl_client_dict_put_remove deleter setter) -∗
    put setter -∗ remove deleter -∗
    receiver p x -∗ receiver k key -∗ receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ v,
      receiver p x ∗ receiver k key ∗ receiver q value ∗
      ∃ after, ⌜valid after x /\ search_rows after x key = None⌝ ∗
        int_result runtime status_code (Returned tt) after v }}.
  Proof.
    iIntros (Hvalid) "Hfn Hput Hremove Hp Hk Hq Hw".
    have Hstable : forall mid, write_call model DictWrite x key (Some value) w
        (Returned tt) mid -> valid mid x.
    { intros mid Hput. apply (write_exact target exc common _ _ _ _) in Hput as [_ ->].
      by apply result_valid. }
    iPoseProof (wp_put_remove runtime receiver model client setter deleter p k q
      x key value w Hvalid Hstable with "Hfn Hput Hremove Hp Hk Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out after Hcalls) "Hv".
    have [Hset [Hdelete [Hfinal [Hgone _]]]] := set_then_remove target exc w x key value Hvalid.
    rewrite /write_then_delete
      (chain_at _ _ tt w (result_world w x key (Some value))
        (write_exact target exc common w x key (Some value))) in Hcalls.
    apply (write_exact target exc common _ _ _ _) in Hcalls as [-> ->].
    iEval (rewrite Hdelete) in "Hv". iExists _. by iFrame.
  Qed.
End Storage.
