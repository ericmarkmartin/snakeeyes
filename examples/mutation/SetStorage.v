From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Mutation SetRemoval
  SetStorage LinearSet LinearSearch LinearAdd LinearRemoval.
From SnakeEyes.CAPI Require Import Unary Binary Reference Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof Sets.

(* These client specializations use the same generated Caesium bodies
   as the callback and allocator traces. The linear implementation has
   stronger postconditions because its callbacks leave the heap alone. *)
Section Sets.
  Context `{!refinedcG Σ, Countable Id} {maximum : Z}.
  Variable runtime : set_world Id -> option Id -> iProp Σ.
  Variable receive owned : loc -> Id -> iProp Σ.
  Variable common : hash_value maximum.
  Variables target negative exc : Id.
  Local Notation m := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation add := (set_add_spec runtime receive m).
  Local Notation contains := (key_spec runtime receive m (ContainsKey SetTable)).
  Local Notation remove := (key_spec runtime receive m DiscardKey).
  Local Notation take := (set_pop_spec runtime receive owned m).
  Local Notation reset := (set_clear_spec runtime receive m).

  Lemma wp_storage_add_contains client put test p q w x key :
    good w x ->
    fntbl_entry client (impl_client_set_add_contains put test) -∗ add put -∗ contains test -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q key ∗
      ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime (inserted common w x key) None }}.
  Proof.
    intros Hgood. have Hput := insert_at common target negative exc w x key Hgood.
    apply (wp_add_contains_known runtime receive m client put test p q x key w
      (Returned true) (inserted common w x key) Hgood).
    - intros mid Hrun. apply Hput in Hrun as [_ ->].
      split; first done. exact (proj1 (inserted_members _ _ _ _ key Hgood)).
    - apply (chain_success_at _ _ tt _ (inserted common w x key)); first exact Hput.
      exact (insert_contains _ _ _ _ _ _ key Hgood).
  Qed.

  Lemma wp_storage_discard client api p q w x key :
    good w x ->
    fntbl_entry client (impl_client_set_discard api) -∗ remove api -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q key ∗
      int_result runtime bool_code (Returned (bool_decide (key ∈ members (table w x))))
        (discarded w x key) v ∗ ⌜key ∉ members (table (discarded w x key) x)⌝ }}.
  Proof.
    iIntros (Hgood) "Hfn Hremove Hp Hq Hw".
    iPoseProof (wp_key_client runtime receive m DiscardKey client api p q x key w Hgood
      with "Hfn Hremove Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hrun) "Hr".
    apply (discard_at common target negative exc w x key Hgood) in Hrun as [-> ->].
    iFrame. iPureIntro. exact (proj2 (discard_valid _ _ _ _ key Hgood)).
  Qed.

  Lemma wp_storage_pop client api p w x i key :
    good w x -> next (table w x) (cursor w x) = Some (i,key) ->
    fntbl_entry client (impl_client_set_pop api) -∗ take api -∗ receive p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receive p x ∗ optional_ref owned (Some key) v ∗
      runtime (removed w x i (i + 1)) None }}.
  Proof.
    iIntros (Hgood Hnext) "Hfn Hpop Hp Hw".
    iPoseProof (wp_pop_client runtime receive owned m client api p x w Hgood
      with "Hfn Hpop Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "H".
    by apply (pop_at _ _ _ _ _ _ _ _ Hgood Hnext) in Hrun as [-> ->].
  Qed.

  Lemma wp_storage_clear_pop client clear pop p w x :
    good w x ->
    fntbl_entry client (impl_client_set_clear_pop clear pop) -∗ reset clear -∗ take pop -∗
    receive p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receive p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (cleared w x) (Some exc) }}.
  Proof.
    iIntros (Hgood) "Hfn Hclear Hpop Hp Hw".
    have [Hvalid [Hempty _]] := clear_valid _ _ _ _ Hgood.
    have Hstable : ∀ mid, empty_set m x w mid -> mutable_set m mid x.
    { intros mid Hrun. apply (clear_at _ _ _ _ _ _ _ Hgood) in Hrun as ->. exact Hvalid. }
    iPoseProof (wp_clear_pop_client runtime receive owned m client clear pop p x w Hgood Hstable
      with "Hfn Hclear Hpop Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "H". destruct Hrun as (mid & Hclear & Hpop).
    apply (clear_at _ _ _ _ _ _ _ Hgood) in Hclear as ->.
    by apply (pop_empty _ _ _ _ _ _ Hvalid Hempty) in Hpop as [-> ->].
  Qed.
End Sets.
