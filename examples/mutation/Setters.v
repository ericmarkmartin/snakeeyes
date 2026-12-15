From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Mutation SetterOverride.
From SnakeEyes.CAPI Require Import Binary Ternary Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : setter_world -> option unit -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable client api p key q : loc.
  Local Notation setting := (set_spec runtime receiver changing_writes AttrWrite).
  Local Notation deleting := (delete_spec runtime receiver changing_writes AttrWrite).

  Lemma wp_changed_setter :
    fntbl_entry client (impl_client_attr_set api) -∗ setting api -∗
    receiver p 2%nat -∗ receiver key 9%nat -∗ receiver q 2%nat -∗ runtime initial_setter None -∗
    WP call_three client p (val_of_loc key) q {{ v, receiver p 2%nat ∗
      receiver key 9%nat ∗ receiver q 2%nat ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
      runtime setter_complete None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hk Hq Hw".
    iPoseProof (wp_set_client runtime receiver changing_writes AttrWrite client api p key q
      2%nat 9%nat 2%nat initial_setter (or_introl (eq_refl _))
      with "Hfn Hapi Hp Hk Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (assignment_complete out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  Lemma wp_changed_deleter :
    fntbl_entry client (impl_client_attr_delete api) -∗ deleting api -∗
    receiver p 2%nat -∗ receiver key 9%nat -∗ runtime setter_complete None -∗
    WP call_pair client p key {{ v, receiver p 2%nat ∗ receiver key 9%nat ∗
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ runtime deletion_complete (Some tt) }}.
  Proof.
    iIntros "Hfn Hapi Hp Hk Hw".
    iPoseProof (wp_delete_client runtime receiver changing_writes AttrWrite client api p key
      2%nat 9%nat setter_complete (or_introl (eq_refl _)) with "Hfn Hapi Hp Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (deletion_complete_error out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  (* For original 9 the hook receives name 10. For subclass 17 the
     identity is unchanged. Both clients recover their original key. *)
  Lemma wp_set_name k :
    is_unicode changing_writes initial_setter k ->
    fntbl_entry client (impl_client_attr_set api) -∗ setting api -∗
    receiver p 13%nat -∗ receiver key k -∗ receiver q 13%nat -∗ runtime initial_setter None -∗
    WP call_three client p (val_of_loc key) q {{ v, receiver p 13%nat ∗
      receiver key k ∗ receiver q 13%nat ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
      runtime (name_complete k 14%nat [13%nat]) None }}.
  Proof.
    iIntros (Hkey) "Hfn Hapi Hp Hk Hq Hw".
    iPoseProof (wp_set_client runtime receiver changing_writes AttrWrite client api p key q
      13%nat k 13%nat initial_setter Hkey with "Hfn Hapi Hp Hk Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (named_assignment k out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  Lemma wp_delete_name k :
    is_unicode changing_writes initial_setter k ->
    fntbl_entry client (impl_client_attr_delete api) -∗ deleting api -∗
    receiver p 13%nat -∗ receiver key k -∗ runtime initial_setter None -∗
    WP call_pair client p key {{ v, receiver p 13%nat ∗ receiver key k ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime (name_complete k 15%nat []) None }}.
  Proof.
    iIntros (Hkey) "Hfn Hapi Hp Hk Hw".
    iPoseProof (wp_delete_client runtime receiver changing_writes AttrWrite client api p key
      13%nat k initial_setter Hkey with "Hfn Hapi Hp Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (named_deletion k out after) Hstep) as [-> ->]. iExact "H".
  Qed.
End Clients.
