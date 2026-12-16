From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReserveCells ObjectRelease UnicodeResizeGuard
  UnicodeMoveFrame UnicodeDropCode.

Local Open Scope string_scope.

(* Only the interned and immortal cases refer to these functions.
   The cache and type readers are shared with resize and _Py_Dealloc. *)
Record ud_extra := UDExtra {
  ud_pop : loc; ud_report : loc; ud_count : loc;
  ud_interp : loc; ud_immortal : loc; ud_dict : loc
}.

Definition ud_body e r u :=
  impl_unicode_dealloc (ud_pop u) (ud_report u) (um_free e)
    (ur_is_compact (um_resize e)) (ud_count u) (re_type r) (ud_interp u)
    (um_has e) (um_cache e) (ud_immortal u) (ud_dict u).

Record ud_frame := UDFrame {
  ud_arg : loc; ud_table : loc; ud_status : loc; ud_state : loc; ud_popped : loc
}.

Definition ud_blocks e r u f :=
  subst_stmt [("unicode", val_of_loc (ud_arg f)); ("interned", val_of_loc (ud_table f));
    ("r", val_of_loc (ud_status f)); ("interp", val_of_loc (ud_state f));
    ("popped", val_of_loc (ud_popped f))] <$> f_code (ud_body e r u).

Ltac ud_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition ud_unused f :=
    (ud_table f ↦|void*| ∗ ud_status f ↦|it_layout i32| ∗
       ud_state f ↦|void*| ∗ ud_popped f ↦|void*|)%I.

  Definition ud_post f Q (_ : val) :=
    (ud_arg f ↦|void*| ∗ ud_unused f ∗ Q)%I.

  Lemma wp_ud_frame e r u p Q :
    fntbl_entry (re_slot r) (ud_body e r u) -∗
    (∀ f, pointer_word (ud_arg f) p -∗ ud_unused f -∗
      WPs Goto "#0" {{ ud_blocks e r u f, ud_post f Q }}) -∗
    WP call_ptr (re_slot r) p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc (re_slot r)) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|d [|k [|? ?]]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & Hd & Hk & _)".
      set f := UDFrame a b c d k. iExists (ud_post f Q). iSplitL.
      + iApply ("Hbody" $! f with "[$Ha] [$Hb $Hc $Hd $Hk]"). done.
      + iIntros (v) "(Ha & (Hb & Hc & Hd & Hk) & Hpost)". by iFrame.
  Qed.
End Frame.
