From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls ConstructorCases.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference Calls.
From SnakeEyes.Examples.Calls Require Import Code Proof.

Section Constructors.
  Context `{!refinedcG Σ}.
  Variable runtime : constructor_world -> option constructor_error -> iProp Σ.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.
  Variable client api p q r : loc.
  Local Notation nullary := (noargs_spec ctor_calls runtime receiver owned_ref).
  Local Notation positional := (args_spec ctor_calls runtime receiver owned_ref).
  Local Notation keywords := (kwargs_spec ctor_calls runtime receiver owned_ref).

  (* The same client propagates the creator's exception, a failing
     initializer, or the TypeError produced during result validation. *)
  Lemma wp_construct mode :
    fntbl_entry client (impl_client_kwargs api) -∗ keywords api -∗
    receiver p 1%nat -∗ receiver q 9%nat -∗ live_argument receiver r (Some 8%nat) -∗
    runtime (begin_call mode) None -∗
    WP call_three client p (val_of_loc q) r {{ v,
      receiver p 1%nat ∗ receiver q 9%nat ∗ live_argument receiver r (Some 8%nat) ∗
      new_ref_result runtime owned_ref (ctor_outcome mode) (ctor_after mode ctor_args) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hr Hw".
    iPoseProof (wp_kwargs ctor_calls runtime receiver owned_ref client api
      with "Hfn Hapi") as "#Hclient".
    iPoseProof ("Hclient" $! p q r 1%nat 9%nat (Some 8%nat) (begin_call mode)
      with "[] [] Hp Hq Hr Hw") as "H"; [done|done|].
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (ctor_complete mode ctor_args out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  Lemma wp_foreign_result :
    fntbl_entry client (impl_client_noargs api) -∗ nullary api -∗
    receiver p 1%nat -∗ runtime (begin_call ForeignResult) None -∗
    WP call_ptr client p {{ v, receiver p 1%nat ∗ optional_ref owned_ref (Some 10%nat) v ∗
      runtime (created ForeignResult ctor_empty) None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_noargs ctor_calls runtime receiver owned_ref client api
      with "Hfn Hapi") as "#Hclient".
    iApply (wp_wand with "(Hclient Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (ctor_foreign ctor_empty out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  (* The inherited method returns self. Its receiver and its new
     reference must both reach the caller. *)
  Lemma wp_instance_call :
    fntbl_entry client (impl_client_noargs api) -∗ nullary api -∗
    receiver p 11%nat -∗ runtime (ctor_success ctor_args) None -∗
    WP call_ptr client p {{ v, receiver p 11%nat ∗ optional_ref owned_ref (Some 11%nat) v ∗
      runtime (ctor_self ctor_args ctor_empty) None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_noargs ctor_calls runtime receiver owned_ref client api
      with "Hfn Hapi") as "#Hclient".
    iApply (wp_wand with "(Hclient Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (ctor_inherited_call ctor_args ctor_empty out after) Hstep) as [-> ->].
    iExact "H".
  Qed.

  Lemma wp_type_application mode :
    fntbl_entry client (impl_client_args api) -∗ positional api -∗
    receiver p 0%nat -∗ live_argument receiver q (Some 9%nat) -∗
    runtime (begin_call mode) None -∗
    WP call_pair client p q {{ v, receiver p 0%nat ∗ live_argument receiver q (Some 9%nat) ∗
      optional_ref owned_ref (Some 12%nat) v ∗ runtime (begin_call mode) None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_args ctor_calls runtime receiver owned_ref client api
      with "Hfn Hapi") as "#Hclient".
    iPoseProof ("Hclient" $! p q 0%nat (Some 9%nat) (begin_call mode)
      with "[] Hp Hq Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (ctor_query mode out after) Hstep) as [-> ->]. iExact "H".
  Qed.
End Constructors.
