From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Binary Stack BufferLayout.
From SnakeEyes.CPython Require Import Fields GeometryCode BufferVectors BufferAxis BufferColumns
  BufferFields BufferWalk BufferTraversal.

Local Open Scope string_scope.

Section Traversal.
  Context `{!refinedcG Σ}.

  Definition traversal_stack frame : iProp Σ :=
    (view_arg frame ↦|void*| ∗ indices_arg frame ↦|void*| ∗
      axis_index frame ↦|it_layout i32| ∗ cursor frame ↦|void*|)%I.

  Lemma wps_traversal_return frame p q kv i target (Φ : val -> iProp Σ) :
    traversal_layout frame -> val_to_Z kv i32 = Some i ->
    traversal_state frame p q kv target -∗
    (traversal_stack frame -∗ Φ (val_of_loc target)) -∗
    WPs Goto "#3" {{ traversal_blocks frame, Φ }}.
  Proof.
    iIntros ((Ha & Hb & Hk & Hcur) Hkv) "(Ha & Hb & Hk & Hcur) HΦ".
    traversal_jump. wps_bind. iPoseProof (read_local _ target Hcur) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Hcur"). iIntros "Hcur". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hk Hkv with "Hk") as "Hk".
    iPoseProof (forget_pointer _ _ Hcur with "Hcur") as "Hcur". iApply "HΦ". by iFrame.
  Qed.

  Local Notation axes_of := SnakeEyes.Runtime.BufferLayout.option_list.

  (* One index consumes one motion, including a possible pointer load.
     The continuation restores the entire path and both array loans. *)
  Lemma wps_traversal_loop frame p q base g f k indices target kv i here steps subs (Φ : val -> iProp Σ) :
    traversal_layout frame -> val_to_Z kv i32 = Some i ->
    i = axis_position true (Z.of_nat (dimensions g)) (length indices) ->
    length (axes_of steps) = length indices -> sub_count subs (length indices) ->
    Forall signed_step (path (axes_of steps) indices (axes_of subs)) ->
    column_loan (geometry_fields p base g) (p +ₗ 56) i 1 steps -∗
    column_loan (geometry_fields p base g) (p +ₗ 64) i 1 subs -∗
    traversal_state frame p q kv here -∗ geometry_fields p base g -∗
    axis_vector (axis_number f) q i 1 indices -∗
    walk k here (path (axes_of steps) indices (axes_of subs)) target -∗
    (traversal_stack frame -∗ geometry_fields p base g -∗
     axis_vector (axis_number f) q i 1 indices -∗
     walk k here (path (axes_of steps) indices (axes_of subs)) target -∗
     Φ (val_of_loc target)) -∗
    WPs Goto "#1" {{ traversal_blocks frame, Φ }}.
  Proof.
    revert kv i here steps subs. induction indices as [|x xs IH].
    all: intros kv i here steps subs Hl Hkv Hpos Hlen Hcount Hfits;
      iIntros "#Hsteps #Hsubs Hstate Hview Hidx Hwalk Hdone";
      iApply (wps_traversal_test _ _ _ _ _ _ _ _ _ _ Hl Hkv Hpos with "Hstate Hview");
      iIntros "Hstate Hview".
    - have Hempty : axes_of steps = [] by apply length_zero_iff_nil.
      rewrite Hempty. simpl path. simpl walk. iDestruct "Hwalk" as "[#Htarget %Heq]". subst target.
      iApply (wps_traversal_return _ _ _ _ _ _ _ Hl Hkv with "Hstate").
      iIntros "Hstack". by iApply ("Hdone" with "Hstack Hview Hidx [$Htarget]").
    - destruct steps as [[|s ss]|]; try discriminate. injection Hlen as Hss.
      have Hnonempty : subs <> Some [] by intros ->; discriminate.
      change (axes_of (Some (s :: ss))) with (s :: ss) in Hfits |- *.
      rewrite path_cons in Hfits |- *. apply Forall_cons in Hfits as [Hdelta Htail].
      iDestruct "Hidx" as "[Hx Hidx]".
      iDestruct (open_walk with "Hwalk") as (next) "(#Hnext & Hhop & Hwalk & Hclose)".
      iApply (wps_traversal_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hkv Hpos
        (signed_delta _ _ Hdelta) Hnonempty with "Hsteps Hsubs Hnext Hstate Hview Hx Hhop").
      iIntros (v Hv) "Hstate Hview Hx Hhop".
      iPoseProof (column_tail with "Hsteps") as "#Hss".
      iDestruct (advance_sub _ _ _ _ _ Hcount with "Hsubs") as "[%Hsub #Hsub]".
      iApply (IH v (i + 1)%Z next (Some ss) (sub_tail subs) Hl Hv
        (axis_position_next _ _ _ _ Hpos) Hss Hsub Htail
        with "Hss Hsub Hstate Hview Hidx Hwalk").
      iIntros "Hstack Hview Hidx Hwalk".
      by iApply ("Hdone" with "Hstack Hview [$Hx $Hidx] (Hclose Hhop Hwalk)").
  Qed.

  Definition traversal_post frame p q base g f k indices target v : iProp Σ :=
    (traversal_stack frame ∗ ⌜val_to_loc v = Some target⌝ ∗
     geometry_fields p base g ∗ numbers f q indices ∗ walk k base (moves g indices) target)%I.

  Lemma wps_get_pointer frame p q base g f k indices target :
    has_layout_loc (view_arg frame) void* -> has_layout_loc (indices_arg frame) void* ->
    valid_indices (max_int ssize_t) g indices ->
    view_arg frame ↦ val_of_loc p -∗ indices_arg frame ↦ val_of_loc q -∗
    axis_index frame ↦|it_layout i32| -∗ cursor frame ↦|void*| -∗
    geometry_fields p base g -∗ numbers f q indices -∗ walk k base (moves g indices) target -∗
    WPs Goto "#0" {{ traversal_blocks frame, traversal_post frame p q base g f k indices target }}.
  Proof.
    iIntros (Ha Hb Hvalid) "Ha Hb Hk Hcur (#Hp & Hbuf & Hrest) Hidx Hwalk".
    destruct (traversal_lengths _ _ _ Hvalid) as (Hlen & Hsteps & Hsubs).
    destruct Hvalid as (Hg & _ & _ & Hfits).
    iDestruct (walk_start with "Hwalk") as "#Hbase".
    iPoseProof (read_view_pointer _ _ "buf" _ ltac:(by eexists) Ha with "Hp Hbase") as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iEval (rewrite (proj1 (proj2 (geometry_offsets p)))) in "Hcast".
    traversal_jump. wps_bind. iApply ("Hcast" with "[$Ha $Hbuf]"). iIntros "[Ha Hbuf]".
    iApply (wps_store _ _ _ PtrOp with "Hcur"); first apply val_of_loc_n_length.
    iIntros (Hcur) "Hcur". iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first done.
    iIntros (Hk) "Hk".
    have Hl : traversal_layout frame by repeat split.
    have Hpos : 0%Z = axis_position true (Z.of_nat (dimensions g)) (length indices).
    { rewrite /axis_position Hlen. lia. }
    iDestruct (view_columns p base g Hg) as "(_ & #Hsteps & #Hsubs)".
    iDestruct (open_numbers f q 0 indices with "[Hidx]") as "[Hidx Hrestore]".
    { by rewrite /axis_address offset_loc_0. }
    iApply (wps_traversal_loop _ _ _ _ _ _ _ indices target (i2v 0 i32) 0 base (strides g)
      (suboffsets g) _ Hl ltac:(done) Hpos Hsteps Hsubs Hfits
      with "Hsteps Hsubs [$Ha $Hb $Hk $Hcur] [$Hp $Hbuf $Hrest] Hidx Hwalk").
    iIntros "Hstack Hview Hidx Hwalk". iPoseProof ("Hrestore" with "Hidx") as "Hidx".
    rewrite /axis_address offset_loc_0. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.

  Theorem wp_PyBuffer_GetPointer api :
    fntbl_entry api impl_PyBuffer_GetPointer -∗ pointer_api api.
  Proof.
    iIntros "#Hapi" (f k). iIntros "!>" (p q g base indices target Hvalid) "Hview Hidx Hwalk".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q] with "Hapi").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst. inversion H2; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|cur [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hi & Hcur & _)".
      set frame := Traverse a b i cur.
      iExists (traversal_post frame p q base g f k indices target). iSplitL.
      + by iApply (wps_get_pointer frame _ _ _ _ _ _ _ _ Ha Hb Hvalid
          with "Ha Hb Hi Hcur Hview Hidx Hwalk").
      + iIntros (v) "((Ha & Hb & Hi & Hcur) & %Hv & Hrest)".
        iFrame. iExists target. by iFrame.
  Qed.
End Traversal.
