From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo TypeSpec.
From SnakeEyes.CAPI Require Import Unary Nullary Indexed Stack Reference TypeInfo TypeSpec.
From SnakeEyes.Examples.Length Require Import Code Proof.

Local Open Scope string_scope.

Definition box_declaration (box : loc) :=
  Declare [115;110;97;107;101;101;121;101;115;46;66;111;120]
          0 0 0 [(45, Some box)].

(* The anonymous PyType_Slot layout comes from the same generated
   header declarations as the assignment in make_box_type. *)
Local Notation slot_layout := struct___cerbty_unnamed_tag_954.

Lemma box_slot_layout table :
  ly_size slot_layout = 16%nat /\
  table at{slot_layout}ₗ "pfunc" = (table +ₗ 8).
Proof. by split. Qed.

Section Registration.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : creation_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable payloads : declaration loc -> iProp Σ.

  Definition box_globals spec name table box : iProp Σ :=
    (spec_fields spec name table (box_declaration box) ∗
     loc_in_bounds table 16 ∗ integer_field table i32 45 ∗
     (table +ₗ 8) ↦|void*| ∗ slot_array (table +ₗ 16) [])%I.

  Definition box_action box :=
    create model final_slot type_alignment FromSpec (simple_request (box_declaration box)).

  Definition registration_post spec box w v : iProp Σ :=
    (spec_memory payloads spec (box_declaration box) ∗
     object_post runtime owned (box_action box w) v)%I.

  Theorem wp_make_box_type client spec name table box api w :
    box.2 <> 0 -> admissible model w (simple_request (box_declaration box)) ->
    fntbl_entry client (impl_make_box_type table spec api box) -∗
    construct_api model runtime receiver owned payloads FromSpec api -∗
    box_globals spec name table box -∗ payloads (box_declaration box) -∗ runtime w None -∗
    WP Call (Val client) [] {{ registration_post spec box w }}.
  Proof.
    iIntros (Hbox Hok) "Hfn Hapi (Hfields & #Htable & Hidx & Hp & Hsentinel) Hpayload Hw".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /AddrOf /=. wps_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    (* Expose a value so the assignment tactic moves to its left side. *)
    remember (val_of_loc box) as callback. wps_bind. subst callback. wp_bind.
    iAssert (loc_in_bounds (table offset{layout_of slot_layout}ₗ 0) 0) as "#Hfirst".
    { rewrite offset_loc_0. iApply (loc_in_bounds_shorten with "Htable"). lia. }
    iApply (wp_ptr_offset with "Hfirst"); [apply val_to_of_loc|apply (i2v_bool_Some false)|].
    iNext. rewrite offset_loc_0.
    iApply (wp_get_member _ _ table slot_layout with "Htable"); [apply val_to_of_loc|by eexists|].
    iNext. rewrite (proj2 (box_slot_layout table)).
    have Hv : has_layout_val (val_of_loc box) void* by apply val_of_loc_n_length.
    iApply (wps_store _ _ _ PtrOp _ _ Hv with "Hp").
    iIntros (Hp) "Hp". wps_bind.
    iPoseProof (wp_from_spec model runtime receiver owned payloads api (box_declaration box)
      spec w Hok with "Hapi [Hfields Hidx Hp Hsentinel Hpayload] Hw") as "Hcall".
    { iExists name, table. iFrame "Hfields Hpayload". simpl.
      iFrame "Htable Hidx Hsentinel". rewrite /slot_function /pointer_field /=. by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "H". by iApply wps_return.
  Qed.
  (* Registration does not freeze the type. A later query must use
     the slot fact for its own world, or prove it has survived. *)
  Definition registered_length cls w : iProp Σ :=
    (∃ fn, ⌜usable (types model) w cls ∧ slots (types model) w cls 45 = Some fn⌝ ∗
           fntbl_entry fn impl_box_length)%I.

  Definition slot_survives box w cls after :=
    let req : request O loc := simple_request (box_declaration box) in
    forall mid plan, prepare model FromSpec req w (Returned plan) mid ->
      install model req plan mid (Returned cls) after ->
      stable_slot model req mid cls after 45.

  Lemma registered_result box w cls after :
    box_action box w (Returned cls) after -> slot_survives box w cls after ->
    fntbl_entry box impl_box_length -∗ registered_length cls after.
  Proof.
    iIntros (Haction Hsurvives) "Hbox". iExists box. iFrame.
    iPureIntro. apply (created_slot model final_slot type_alignment FromSpec
      (simple_request (box_declaration box)) w cls after 45 box); done.
  Qed.

  Theorem wp_make_registered_box client spec name table box api w :
    box.2 <> 0 -> admissible model w (simple_request (box_declaration box)) ->
    (∀ cls after, slot_survives box w cls after) ->
    fntbl_entry client (impl_make_box_type table spec api box) -∗ fntbl_entry box impl_box_length -∗
    construct_api model runtime receiver owned payloads FromSpec api -∗
    box_globals spec name table box -∗ payloads (box_declaration box) -∗ runtime w None -∗
    WP Call (Val client) [] {{ v,
      spec_memory payloads spec (box_declaration box) ∗
      ∃ out after, ⌜box_action box w out after⌝ ∗ new_ref_result runtime owned out after v ∗
        match out with Returned cls => registered_length cls after | Raised _ => True end }}.
  Proof.
    iIntros (Hbox Hok Hstable) "Hfn Hbody Hapi Hglobals Hpayload Hw".
    iPoseProof (wp_make_box_type _ _ _ _ _ _ _ Hbox Hok with "Hfn Hapi Hglobals Hpayload Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Haction) "Hresult". iExists out, after. iFrame.
    iSplit; first done. destruct out as [cls|e]; last done.
    iApply (registered_result _ _ _ _ Haction (Hstable cls after) with "Hbody").
  Qed.

  Theorem wp_registered_length_slot api p cls w index :
    val_to_Z index i32 = Some 45 ->
    registered_length cls w -∗ slot_api (types model) runtime receiver api -∗
    receiver p cls -∗ runtime w None -∗
    WP call_index api p index {{ v,
      receiver p cls ∗ runtime w None ∗
      ∃ fn, ⌜val_to_loc v = Some fn ∧ fn.2 ≠ 0⌝ ∗
        □ ∀ self, WP call_ptr fn self {{ r, ⌜val_to_Z r ssize_t = Some 7⌝ }} }}.
  Proof.
    iIntros (Hi) "Hslot #Hapi Hp Hw".
    iDestruct "Hslot" as (fn [Htype Hfn]) "#Hbody".
    iPoseProof ("Hapi" $! (p,index) (cls,45) w with "[] [$Hp] Hw") as "H"; try done.
    iApply (wp_wand with "H"). iIntros (v) "[[Hp _] H]".
    iDestruct "H" as (out after Hstep Hv) "Hw".
    change (out = Returned (slots (types model) w cls 45) /\ after = w) in Hstep.
    rewrite Hfn in Hstep. destruct Hstep as [-> ->]. iFrame. iExists fn.
    iSplit; first done. iIntros "!>" (self). iApply (wp_box_length with "Hbody"). done.
  Qed.
End Registration.
