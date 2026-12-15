From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.CAPI Require Import Stack Reference CString Constants.
From SnakeEyes.CPython Require Import ConstantTable ConstantCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition object_filename_bytes : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$>
    String.list_ascii_of_string "Objects/object.c".

Section Constant.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : constant_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Local Notation post := (constant_post model runtime owned_ref live address).
  Local Notation spec := (constant_spec model runtime owned_ref live address).

  (* The same initialized table is used by both getters. Valid table
     entries must remain live for the lifetime of this interpreter. *)
  Definition constant_view table : iProp Σ :=
    (□ ∀ n c w err, ⌜constant_of_id n = Some c⌝ -∗ runtime w err -∗
      ∃ p, ⌜∀ later, borrowed live address later (Some (constant_object model c))
        (val_of_loc p)⌝ ∗ loc_in_bounds table 80 ∗ constant_slot table n p ∗
        (constant_slot table n p -∗ runtime w err))%I.

  (* CPython treats every constant as immortal. A strong getter issues a
     logical root without modifying the header. A borrow needs no root. *)
  Definition constant_grant access : iProp Σ :=
    (□ ∀ c w err, runtime w err ={⊤}=∗
      let x := constant_object model c in
      (if access is StrongConstant then owned_ref (address w x) x else emp) ∗
      runtime w err)%I.

  Lemma grant_borrowed : ⊢ constant_grant BorrowConstant.
  Proof. by iIntros "!>" (c w err) "$". Qed.

  Definition invalid_id filename (bad : loc) n w err : iProp Σ :=
    (⌜constant_of_id n = None⌝ -∗ runtime w err -∗
       cstring filename object_filename_bytes ∗
       (cstring filename object_filename_bytes -∗
         WP Call (Val bad) [Val filename; Val (i2v 3077 i32)]
           {{ _, ∃ e after, ⌜invalid_constant model n w err e after⌝ ∗ runtime after (Some e) }}))%I.

  Definition invalid_ids filename bad : iProp Σ := (□ ∀ n w err, invalid_id filename bad n w err)%I.

  Local Ltac constant_jump :=
    iApply wps_goto; [by rewrite /constant_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Lemma wp_get_constant_at access api table filename bad v n w err :
    val_to_Z v u32 = Some n ->
    fntbl_entry api (impl_Py_GetConstant table filename bad) -∗
    constant_view table -∗ constant_grant access -∗
    invalid_id filename bad n w err -∗ runtime w err -∗
    WP Call (Val api) [Val v] {{ post access n w err }}.
  Proof.
    iIntros (Hv) "Hfn #Htable #Hgrant Hbad Hw".
    have Hn : 0 <= n <= 4294967295 by apply (val_to_Z_in_range v u32).
    iApply wp_fupd.
    iApply (wp_constant_frame _ _ _ n with "Hfn"); try done.
    iIntros (a Ha) "Ha". constant_jump. wps_bind.
    iApply (wp_constant_test a v n _ Ha Hv with "Ha"). iIntros "Ha".
    case_bool_decide as Hin.
    - have Hvalid : is_Some (constant_of_id n).
      { rewrite constant_lookup; last lia. apply lookup_lt_is_Some_2.
        change (Z.to_nat n < 10)%nat. lia. }
      destruct Hvalid as [c Hc].
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. constant_jump.
      iDestruct ("Htable" $! n c w err with "[] Hw") as (p Hlive)
        "(#Hbounds & Hslot & Hclose)"; first done.
      iPoseProof (wp_constant_slot table a v n p Ha Hv Hin with "Hbounds") as "#Hread".
      wps_bind. iApply ("Hread" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]".
      iApply wps_return. iSplitL "Ha"; first by iApply (forget_int _ _ _ _ Ha Hv with "Ha").
      iMod ("Hgrant" $! c w err with "(Hclose Hslot)") as "[Href Hw]". iModIntro.
      rewrite /constant_post Hc. iFrame "Hw". iSplit; first done.
      destruct access; last done. iExists p.
      destruct (Hlive w) as (_ & Hp & Hnz).
      rewrite val_to_of_loc in Hp. injection Hp as ->. iFrame. by rewrite val_to_of_loc.
    - have Hinvalid : constant_of_id n = None.
      { rewrite constant_lookup; last lia. apply lookup_ge_None_2.
        change (10 <= Z.to_nat n)%nat. lia. }
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. constant_jump.
      iDestruct ("Hbad" with "[] Hw") as "[Hfile Hbad]"; first done.
      wps_bind. iApply (wp_wand with "(Hbad Hfile)"). iIntros (r) "Herror".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_int _ _ _ _ Ha Hv with "Ha").
      iModIntro. rewrite /constant_post Hinvalid. iFrame. by rewrite val_to_of_loc.
  Qed.

  Lemma wp_Py_GetConstant access api table filename bad :
    fntbl_entry api (impl_Py_GetConstant table filename bad) -∗
    constant_view table -∗ constant_grant access -∗ invalid_ids filename bad -∗ spec access api.
  Proof.
    iIntros "#Hfn #Htable #Hgrant #Hbad !>" (v n w err Hv) "Hw".
    iApply (wp_get_constant_at _ _ _ _ _ _ _ _ _ Hv with "Hfn Htable Hgrant [] Hw").
    by iApply "Hbad".
  Qed.

  Lemma wp_valid_constant access api table filename bad v n c w err :
    val_to_Z v u32 = Some n -> constant_of_id n = Some c ->
    fntbl_entry api (impl_Py_GetConstant table filename bad) -∗
    constant_view table -∗ constant_grant access -∗ runtime w err -∗
    WP Call (Val api) [Val v] {{ post access n w err }}.
  Proof.
    iIntros (Hv Hc) "Hfn Htable Hgrant Hw".
    iApply (wp_get_constant_at _ _ _ _ _ _ _ _ _ Hv with "Hfn Htable Hgrant [] Hw").
    iIntros (Hnone). congruence.
  Qed.

  Lemma wp_forward_constant api get v n (Φ : val -> iProp Σ) :
    val_to_Z v u32 = Some n ->
    fntbl_entry api (impl_Py_GetConstantBorrowed get) -∗
    WP Call (Val get) [Val v] {{ Φ }} -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hcall".
    iApply (wp_constant_frame _ _ _ n with "Hfn"); try done.
    iIntros (a Ha) "Ha". constant_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". by iApply (forget_int _ _ _ _ Ha Hv with "Ha").
  Qed.

  (* The borrowed wrapper calls the same getter. Apply its borrowed
     interpretation directly, so no root is acquired and discarded. *)
  Lemma wp_Py_GetConstantBorrowed api get :
    fntbl_entry api (impl_Py_GetConstantBorrowed get) -∗
    spec BorrowConstant get -∗ spec BorrowConstant api.
  Proof.
    iIntros "#Hfn #Hget !>" (v n w err Hv) "Hw".
    iApply (wp_forward_constant _ _ _ _ _ Hv with "Hfn").
    by iApply ("Hget" with "[] Hw").
  Qed.
End Constant.
