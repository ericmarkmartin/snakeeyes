From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields Thread ReferenceWrappers BufferFields BufferCode
  BufferMethods BufferStorage.

Local Open Scope string_scope.

Definition release_blocks dec ty a b c :=
  subst_stmt [("view", val_of_loc a); ("pb", val_of_loc b); ("obj", val_of_loc c)] <$>
    f_code (impl_PyBuffer_Release dec ty).

Ltac release_jump :=
  iApply wps_goto; [by rewrite /release_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Release.
  Context `{!refinedcG Σ}.

  Definition release_post a b c (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v)%I.

  Lemma wp_release_frame api dec ty p (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    (∀ a b c, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗ b ↦|void*| -∗ c ↦|void*| -∗
       WPs Goto "#0" {{ release_blocks dec ty a b c, release_post a b c Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi Hbody". iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst. inversion H1; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      iExists (release_post a b c Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hb Hc").
      + iIntros (u) "(Ha & Hb & Hc & HΦ)". by iFrame.
  Qed.

  (* A raw, unowned descriptor takes the early return. This case
     needs neither a ticket nor any reference-counting assumptions. *)
  Lemma wp_release_unowned api dec ty p :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗ loc_in_bounds p 80 -∗
    pointer_cell (p +ₗ 8) NULL_loc -∗
    WP call_ptr api p {{ _, pointer_cell (p +ₗ 8) NULL_loc }}.
  Proof.
    iIntros "Hapi #Hp Howner". iApply (wp_release_frame with "Hapi").
    iIntros (a b c Ha) "Ha Hb Hc". release_jump. wps_bind.
    iApply (wp_view_pointer _ _ "obj" _ _ ltac:(by eexists) Ha with "Hp Ha Howner").
    iIntros (v Hv) "Ha Howner".
    iApply (wps_store _ _ _ PtrOp with "Hc"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    release_jump. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_reference _ _ _ Hc Hv with "Hc") as "Hc". by iFrame.
  Qed.

  Lemma wp_release_owned api dec ty p owner (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    loc_in_bounds p 80 -∗ loc_in_bounds owner 0 -∗ pointer_cell (p +ₗ 8) owner -∗
    (∀ a b c, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦|void*| -∗ c ↦ val_of_loc owner -∗ pointer_cell (p +ₗ 8) owner -∗
       WPs Goto "#1" {{ release_blocks dec ty a b c, release_post a b c Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi #Hp #Howner Hobj Hnext". iApply (wp_release_frame with "Hapi").
    iIntros (a b c Ha) "Ha Hb Hc". release_jump. wps_bind.
    iPoseProof (read_view_pointer _ _ "obj" _ ltac:(by eexists) Ha with "Hp Howner") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
    iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_test_nonnull with "Howner"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    release_jump. by iApply ("Hnext" with "[] [] Ha Hb Hc Hobj").
  Qed.

  Lemma wps_select_release dec ty a b c p owner target (R Q : iProp Σ) Φ :
    has_layout_loc a void* -> has_layout_loc c void* ->
    fntbl_entry ty impl_Py_TYPE -∗ a ↦ val_of_loc p -∗ b ↦|void*| -∗ c ↦ val_of_loc owner -∗
    buffer_loan owner "bf_releasebuffer" target R -∗
    (R -∗ match target with
     | Some fn => WP call_pair (fn_loc fn) owner p {{ _, Q }}
     | None => |={⊤}=> Q
     end) -∗
    (a ↦ val_of_loc p -∗ b ↦|void*| -∗ c ↦ val_of_loc owner -∗ Q -∗
       WPs Goto "#2" {{ release_blocks dec ty a b c, Φ }}) -∗
    WPs Goto "#1" {{ release_blocks dec ty a b c, Φ }}.
  Proof.
    iIntros (Ha Hc) "#Htype Ha Hb Hc Hloan Hcall Hnext". release_jump.
    iApply (wps_buffer_table _ _ _ _ _ _ _ _ _ _ Hc with "Htype Hc Hb Hloan").
    iIntros (table Hb) "Hc Hb Hslot Hclose". wps_bind.
    iPoseProof (read_local _ table Hb) as "#Htable".
    iApply (wp_method_check _ _ _ struct_buffer "bf_releasebuffer" _ _ ltac:(by eexists)
      with "Htable Hb Hslot").
    iIntros "Hb Hslot". destruct target as [fn|].
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. release_jump. wps_bind.
      iApply wp_call_bind.
      iApply (read_buffer_slot _ _ "bf_releasebuffer" fn ltac:(by eexists) Hb with "[$Hb $Hslot]").
      iIntros "[Hb Hslot]". simpl.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hcall (Hclose Hslot))"). iIntros (v) "HQ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      by iApply ("Hnext" with "Ha Hb Hc HQ").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. release_jump.
      iMod ("Hcall" with "(Hclose Hslot)") as "HQ".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      by iApply ("Hnext" with "Ha Hb Hc HQ").
  Qed.

  Lemma wps_drop_owner dec ty a b c p owner Φ :
    has_layout_loc a void* -> has_layout_loc c void* ->
    a ↦ val_of_loc p -∗ b ↦|void*| -∗ c ↦ val_of_loc owner -∗ release_space p -∗
    (cleared_view p -∗ WP call_ptr dec owner {{ _, Φ VOID }}) -∗
    WPs Goto "#2" {{ release_blocks dec ty a b c, release_post a b c Φ }}.
  Proof.
    iIntros (Ha Hc) "Ha Hb Hc Hspace Hdec". release_jump.
    iApply (wps_clear_owner _ _ _ _ _ Ha with "Ha Hspace"). iIntros "Ha Hclear".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local c owner Hc) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Hc"). iIntros "Hc".
    iApply (wp_wand with "(Hdec Hclear)"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
  Qed.
End Release.
