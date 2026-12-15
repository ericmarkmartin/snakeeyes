From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps GCTrackFrame MemoryErrorCode
  NoMemoryGuard NoMemory ReserveFields ReserveState ReserveCells.

Local Open Scope string_scope.

Record reserve_frame := ReserveFrame {
  allow_slot : loc;
  args_slot : loc;
  kwds_slot : loc;
  self_slot : loc;
  interp_slot : loc;
  state_slot : loc;
}.

Definition reserve_blocks e c d f :=
  subst_stmt [("allow_allocation", val_of_loc (allow_slot f));
    ("args", val_of_loc (args_slot f)); ("kwds", val_of_loc (kwds_slot f));
    ("self", val_of_loc (self_slot f)); ("interp", val_of_loc (interp_slot f));
    ("state", val_of_loc (state_slot f))] <$> f_code (reserve_body e c d).

(* The large interpreter layouts appear in address expressions. Hide
   them while simplifying substitution, then restore the exact terms. *)
Ltac reserve_jump :=
  iApply wps_goto;
    [rewrite /reserve_blocks lookup_fmap /reserve_body; cbn [impl_get_memory_error f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext];
  let i := fresh "is_layout" in let r := fresh "rt_layout" in let k := fresh "singleton_layout" in
  remember struct__is as i; remember struct_runtime as r; remember struct_singletons as k;
  rewrite /subst_stmt /subst_l /subst /=; subst i r k.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition reserve_inputs f : iProp Σ :=
    (⌜has_layout_loc (allow_slot f) (it_layout i32)⌝ ∗
     allow_slot f ↦ i2v 0 i32 ∗ args_slot f ↦|void*| ∗ kwds_slot f ↦|void*|)%I.

  Definition reserve_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (reserve_inputs f ∗ self_slot f ↦|void*| ∗ interp_slot f ↦|void*| ∗
      state_slot f ↦|void*| ∗ Φ v)%I.

  Lemma wp_reserve_frame e c d Φ :
    fntbl_entry (memory_get e) (reserve_body e c d) -∗
    (∀ f, reserve_inputs f -∗ self_slot f ↦|void*| -∗ interp_slot f ↦|void*| -∗
      state_slot f ↦|void*| -∗
      WPs Goto "#0" {{ reserve_blocks e c d f, reserve_post f Φ }}) -∗
    WP reserve_call e {{ Φ }}.
  Proof.
    iIntros "Hfn Hnext".
    iApply (wp_call (val_of_loc (memory_get e)) [i2v 0 i32; val_of_loc NULL_loc; val_of_loc NULL_loc]
      with "Hfn").
    - apply val_to_of_loc.
    - constructor; first done. do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|x [|i [|s [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|k ? l3 ? Hk H3]; subst. inversion H3; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hk & _)".
      iDestruct "Hlocals" as "(Hx & Hi & Hs & _)".
      set f := ReserveFrame a b k x i s. iExists (reserve_post f Φ). iSplitL.
      + iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk".
        by iApply ("Hnext" $! f with "[$Ha $Hb $Hk] Hx Hi Hs").
      + iIntros (v) "((%Hl & Ha & Hb & Hk) & Hx & Hi & Hs & Hpost)".
        by iFrame.
  Qed.

  Definition reserve_branch (p : loc) := if decide (p = NULL_loc) then "#9" else "#8".

  Lemma wp_reserve_head e c d t interp p Φ :
    reserve_entries e c d -∗ reserve_thread c t interp -∗
    pointer_word (reserve_head (exception_state interp)) p -∗ wp_if_precond p -∗
    (∀ f, reserve_inputs f -∗ pointer_word (self_slot f) NULL_loc -∗
      interp_slot f ↦|void*| -∗ pointer_word (state_slot f) (exception_state interp) -∗
      reserve_thread c t interp -∗ pointer_word (reserve_head (exception_state interp)) p -∗
      WPs Goto (reserve_branch p) {{ reserve_blocks e c d f, reserve_post f Φ }}) -∗
    WP reserve_call e {{ Φ }}.
  Proof.
    iIntros "#Hentries Hthread Hhead Hp Hnext".
    iPoseProof "Hentries" as "[#Hfn _]".
    iApply (wp_reserve_frame with "Hfn"). iIntros (f) "Hargs Hx Hi Hs".
    reserve_jump. wps_bind. iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hx"); first apply val_of_loc_n_length.
    iIntros (Hx) "Hx". wps_bind.
    iPoseProof (wp_get_exc_state with "Hentries Hthread") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hthread]".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". wps_bind. iApply wp_left_operand.
    iAssert (loc_in_bounds interp (ly_size struct__is)) as "#Hb".
    { by iDestruct "Hthread" as "[$ _]". }
    iDestruct (reserve_bounds with "Hb") as "[#Hbstate _]".
    iPoseProof (read_local_member _ _ struct__Py_exc_state "memerrors_freelist"
      Hs ltac:(by eexists) with "Hbstate") as "#Haddr".
    iPoseProof (read_word _ _ _ p with "Haddr") as "#Hread".
    iApply ("Hread" with "[$Hs $Hhead]"). iIntros "[Hs Hhead]".
    iApply (wp_not_null with "Hp"). rewrite /reserve_branch.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (decide (p = NULL_loc)) as [->|Hnz].
    - rewrite (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H.
      by iApply ("Hnext" with "Hargs [$Hx] Hi [$Hs] Hthread Hhead").
    - rewrite (bool_decide_true (p ≠ NULL_loc)); last done.
      by iApply ("Hnext" with "Hargs [$Hx] Hi [$Hs] Hthread Hhead").
  Qed.
End Frame.
