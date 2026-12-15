From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import IdentityCode Identity.
From SnakeEyes.Runtime Require Import Objects Constants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Reference Constants.
From SnakeEyes.Examples.Constants Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCode Retain ReferenceCounts
  ConstantCode Constant ConstantCounts.

Local Open Scope Z_scope.

Section Constants.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {W E : Type}.
  Variable model : constant_model W Id E.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : W -> option E -> iProp Σ.
  Variable table : loc.

  Local Notation runtime := (constant_runtime model γ heap ptr outside rest table).
  Local Notation address := (λ _ : W, ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation spec := (constant_spec model runtime owned (resident heap) address).
  Local Notation post := (constant_post model runtime owned (resident heap) address).

  Lemma wp_counted_constant client get filename bad :
    constant_lifetime model heap ->
    fntbl_entry client (impl_client_constant get) -∗
    fntbl_entry get (impl_Py_GetConstant table filename bad) -∗
    invalid_ids model runtime filename bad -∗ spec StrongConstant client.
  Proof.
    iIntros (Hlife) "Hclient Hget Hbad".
    iApply (wp_constant _ _ _ _ _ StrongConstant with "Hclient").
    iApply (wp_Py_GetConstant with "Hget [] [] Hbad").
    - by iApply counted_constant_view.
    - by iApply counted_constant_grant.
  Qed.

  Lemma wp_counted_borrowed api get filename bad :
    constant_lifetime model heap ->
    fntbl_entry api (impl_Py_GetConstantBorrowed get) -∗
    fntbl_entry get (impl_Py_GetConstant table filename bad) -∗
    invalid_ids model runtime filename bad -∗ spec BorrowConstant api.
  Proof.
    iIntros (Hlife) "Hapi Hget Hbad".
    iApply (wp_Py_GetConstantBorrowed with "Hapi").
    iApply (wp_Py_GetConstant with "Hget [] [] Hbad").
    - by iApply counted_constant_view.
    - iApply grant_borrowed.
  Qed.

  Lemma wp_counted_constant_borrowed client api get filename bad :
    constant_lifetime model heap ->
    fntbl_entry client (impl_client_constant_borrowed api) -∗
    fntbl_entry api (impl_Py_GetConstantBorrowed get) -∗
    fntbl_entry get (impl_Py_GetConstant table filename bad) -∗
    invalid_ids model runtime filename bad -∗ spec BorrowConstant client.
  Proof.
    iIntros (Hlife) "Hclient Hapi Hget Hbad".
    iApply (wp_constant _ _ _ _ _ BorrowConstant with "Hclient").
    by iApply (wp_counted_borrowed with "Hapi Hget Hbad").
  Qed.

  Lemma wp_counted_promote_constant client api get filename bad retain helper xinc inc :
    constant_lifetime model heap ->
    fntbl_entry client (impl_client_promote_constant api retain) -∗
    fntbl_entry api (impl_Py_GetConstantBorrowed get) -∗
    fntbl_entry get (impl_Py_GetConstant table filename bad) -∗
    fntbl_entry retain (impl_Py_XNewRef helper) -∗
    fntbl_entry helper (impl__Py_XNewRef xinc) -∗
    fntbl_entry xinc (impl_Py_XINCREF inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    invalid_ids model runtime filename bad -∗ spec StrongConstant client.
  Proof.
    iIntros (Hlife) "Hclient Hapi Hget Hretain Hhelper Hxinc Hinc Hbad".
    iApply (wp_promote_constant with "Hclient [Hapi Hget Hbad]").
    - by iApply (wp_counted_borrowed with "Hapi Hget Hbad").
    - iApply (wp_Py_XNewRef with "Hretain Hhelper Hxinc Hinc []").
      iApply constant_borrows.
  Qed.

  (* These valid-ID clients have no error-setter assumption. *)
  Lemma wp_counted_valid_constant client get filename bad v n c w err :
    constant_lifetime model heap -> val_to_Z v u32 = Some n -> constant_of_id n = Some c ->
    fntbl_entry client (impl_client_constant get) -∗
    fntbl_entry get (impl_Py_GetConstant table filename bad) -∗ runtime w err -∗
    WP Call (Val client) [Val v] {{ post StrongConstant n w err }}.
  Proof.
    iIntros (Hlife Hv Hc) "Hclient Hget Hw".
    iApply (wp_forward_scalar _ _ _ _ n with "Hclient"); first done.
    iApply (wp_valid_constant model runtime owned (resident heap) address
      _ get table filename bad v n c w err Hv Hc with "Hget [] [] Hw").
    - by iApply counted_constant_view.
    - by iApply counted_constant_grant.
  Qed.

  Lemma wp_counted_constant_true client api get filename bad test eq v n c w err :
    constant_lifetime model heap -> val_to_Z v u32 = Some n -> constant_of_id n = Some c ->
    fntbl_entry client (impl_client_constant_true api test) -∗
    fntbl_entry api (impl_Py_GetConstantBorrowed get) -∗
    fntbl_entry get (impl_Py_GetConstant table filename bad) -∗
    fntbl_entry test (impl_Py_IsTrue (ptr (constant_object model CTrue)) eq) -∗
    fntbl_entry eq impl_Py_Is -∗ runtime w err -∗
    WP Call (Val client) [Val v]
      {{ r, ⌜val_to_Z r i32 = Some (if c is CTrue then 1 else 0)⌝ ∗ runtime w err }}.
  Proof.
    iIntros (Hlife Hv Hc) "Hclient Hapi Hget Htest Heq Hw".
    iAssert (⌜(ptr (constant_object model CTrue)).2 <> 0⌝)%I as %Hnz.
    { iDestruct "Hw" as "[Htable _]". by iApply (constant_nonnull with "Htable"). }
    have Htrue : singleton_address model (resident heap) address IsTrue
        (ptr (constant_object model CTrue)).
    { intros later. split; first by apply Hlife. by rewrite val_to_of_loc. }
    iPoseProof (wp_Py_IsSingleton model runtime (resident heap) address IsTrue _ eq test Htrue
      with "[] [] Heq Htest") as "#Hsingleton".
    - iApply constant_addresses.
    - iApply constant_allocations.
    - iAssert (WP Call (Val api) [Val v] {{ post BorrowConstant n w err }})%I
        with "[Hapi Hget Hw]" as "Hcall".
      { iApply (wp_forward_constant _ _ _ _ _ Hv with "Hapi").
        iApply (wp_valid_constant model runtime owned (resident heap) address
          _ get table filename bad v n c w err Hv Hc with "Hget [] [] Hw").
        - by iApply counted_constant_view.
        - iApply grant_borrowed. }
      iApply (wp_nested_scalar _ _ _ _ _ n with "Hclient Hcall"); first done.
      iIntros (r) "Hr". rewrite /constant_post Hc.
      iDestruct "Hr" as "(%Hlive & _ & Hw)".
      iPoseProof ("Hsingleton" $! r (constant_object model c) w err with "[] Hw")
        as "Hcheck"; first by iPureIntro; apply Hlive.
      iApply (wp_wand with "Hcheck"). iIntros (result) "[%Hid $]".
      destruct Hid as (k & Hk & Heq). apply true_constant in Heq. by subst k.
  Qed.
End Constants.
