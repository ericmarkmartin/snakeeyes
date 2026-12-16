From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Binary Reference Stack Integral.
From SnakeEyes.Examples.Integral Require Import Code.
Local Open Scope string_scope.

Definition narrow_client op :=
  match op with
  | AsInt => impl_client_as_int
  | AsLong => impl_client_as_long
  | AsLongLong => impl_client_as_ll
  | AsSize => impl_client_as_size
  | AsUnsignedLong => impl_client_as_ulong
  | AsUnsignedLongLong => impl_client_as_ull
  | AsUnsignedLongMask => impl_client_ulong_mask
  | AsUnsignedLongLongMask => impl_client_ull_mask
  end.

Definition construct_client op :=
  match op with
  | FromLong => impl_client_from_long
  | FromLongLong => impl_client_from_ll
  | FromSsize => impl_client_from_ssize
  | FromUnsignedLong => impl_client_from_ulong
  | FromUnsignedLongLong => impl_client_from_ull
  | FromSize => impl_client_from_size
  | BoolFromLong => impl_client_from_bool
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : integral_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  (* The caller supplies the abstract narrowing contract. Profile.v
     selects CPython's per-operation contract, including the separate
     PyLong_AsLongLong cleanup order. *)
  Lemma wp_narrow_client op client api p obj w :
    fntbl_entry client (narrow_client op api) -∗ narrow_spec model runtime receiver op api -∗
    receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ narrow_post model runtime receiver op p obj w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_overflow_client (wide : bool) client api p slot obj w :
    fntbl_entry client ((if wide then impl_client_ll_overflow else impl_client_long_overflow) api) -∗
    overflow_spec model runtime receiver api -∗
    receiver p obj -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
    WP call_pair client p slot {{ overflow_post model runtime receiver p slot obj w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hslot Hw".
    destruct wide; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hslot Hw").
  Qed.

  Lemma wp_construct_client op client api value n w :
    val_to_Z value (source_type op) = Some n ->
    fntbl_entry client (construct_client op api) -∗ construct_spec model runtime owned_ref op api -∗
    runtime w None -∗ WP Call (Val client) [Val value] {{ construct_post model runtime owned_ref op n w }}.
  Proof.
    iIntros (Hv) "Hfn #Hapi Hw".
    have Hbody : construct_client op api = scalar_forwarder (source_type op) api by destruct op; done.
    rewrite Hbody. iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" with "[] Hw"). done.
  Qed.

  Lemma wp_checked_client op client api p x w n :
    policy op ≠ MaskUnsigned -> integer_payload model w x = Some n ->
    bounds (policy op) (max_int (target_type op)) n ->
    fntbl_entry client (narrow_client op api) -∗ narrow_spec model runtime receiver op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v (target_type op) = Some n⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hpolicy Hpayload Hrange) "Hfn Hapi Hp Hw".
    iPoseProof (wp_checked_known model runtime receiver op api p x w n Hpolicy Hpayload Hrange
      with "Hapi Hp Hw") as "H". destruct op; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Lemma wp_mask_client op client api p x w n :
    policy op = MaskUnsigned -> integer_payload model w x = Some n ->
    fntbl_entry client (narrow_client op api) -∗ narrow_spec model runtime receiver op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v (target_type op) =
      Some (n mod (max_int (target_type op) + 1))⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hpolicy Hpayload) "Hfn Hapi Hp Hw".
    iPoseProof (wp_mask_known model runtime receiver op api p x w n Hpolicy Hpayload
      with "Hapi Hp Hw") as "H". destruct op; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Lemma wp_bool_client client api v n w :
    val_to_Z v i64 = Some n -> fntbl_entry client (impl_client_from_bool api) -∗
    construct_spec model runtime owned_ref BoolFromLong api -∗ runtime w None -∗
    WP Call (Val client) [Val v] {{ r,
      optional_ref owned_ref (Some (boolean model (negb (n =? 0)%Z))) r ∗ runtime w None }}.
  Proof.
    iIntros (Hv) "Hfn Hapi Hw".
    iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); first done.
    by iApply (wp_bool_known with "Hapi Hw").
  Qed.

  (* A zero direction alone cannot rule out failure of the index callback.
     The output cell is initialized on both exits. *)
  Lemma wp_direction_client client api p x w :
    fntbl_entry client (impl_client_overflow_direction api) -∗
    overflow_spec model runtime receiver api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ out after,
      ⌜extract model CheckedSigned x w out after⌝ ∗
      ⌜val_to_Z v i32 = Some (overflow_pair out).2⌝ ∗ runtime after (pending_error out) }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iEval (rewrite overflow_spec_equiv) in "Hapi".
    iDestruct "Hapi" as "#Hapi". iPoseProof ("Hapi" with "Hp Hw") as "H".
    iApply (wp_one_local_layout (it_layout i32) "receiver" "flag" with "Hfn"); [done|done|done|].
    iIntros (a slot Ha) "Ha Hslot".
    iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
    iApply wps_goto. { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply @wp_value. simpl.
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out flag [_ Hz]) "[Hslot H]".
    iDestruct "H" as (after Hextract) "[Hp Hw]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hslot Hz with "Hslot"). iIntros "Hslot".
    iApply wps_return. iFrame "Ha". iSplitL "Hslot".
    - iExists flag. iFrame. iPureIntro. split; [exact (val_to_Z_length _ _ _ Hz)|done].
    - iFrame "Hp". iExists out, after. by iFrame.
  Qed.

  Corollary wp_known_direction client api p x w n :
    integer_payload model w x = Some n ->
    fntbl_entry client (impl_client_overflow_direction api) -∗
    overflow_spec model runtime receiver api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      ⌜val_to_Z v i32 = Some (report_overflow (max_int i64) n).2⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hpayload) "Hfn Hapi Hp Hw".
    iPoseProof (wp_direction_client with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "[Hz Hw]". rewrite /extract Hpayload in Hstep.
    destruct Hstep as [-> ->]. by iFrame.
  Qed.
End Clients.
