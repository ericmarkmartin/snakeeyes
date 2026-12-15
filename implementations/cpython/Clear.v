From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception.
From SnakeEyes.CAPI Require Import Unary Exception.
From SnakeEyes.CPython Require Import Fields ExceptionCode Thread Raised.

Local Open Scope string_scope.

Record restore_symbols := {
  restore_type_error : loc;
  restore_traceback_type : loc;
  restore_none_object : loc;
  restore_message : loc;
  restore_set_string : loc;
  restore_decref : loc;
  restore_is_type : loc;
  restore_type : loc;
  restore_xdecref : loc;
  restore_create : loc;
  restore_set : loc;
}.

Definition restore_body env :=
  impl__PyErr_Restore (restore_type_error env) (restore_traceback_type env)
    (restore_none_object env) (restore_message env) (restore_set_string env)
    (restore_decref env) (restore_is_type env) (restore_type env)
    (restore_xdecref env) (restore_create env) (restore_set env).

Definition restore_blocks env (a b c d x y : loc) :=
  subst_stmt [("tstate", val_of_loc a); ("type", val_of_loc b);
              ("value", val_of_loc c); ("traceback", val_of_loc d);
              ("old_traceback", val_of_loc x); ("exc", val_of_loc y)]
    <$> f_code (restore_body env).

Section Restore.
  Context `{!refinedcG Σ}.

  Definition restore_post a b c d x y (Φ : val -> iProp Σ) r : iProp Σ :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ d ↦|void*| ∗
      x ↦|void*| ∗ y ↦|void*| ∗ Φ r)%I.

  Lemma wp_restore_frame f env t Φ :
    fntbl_entry f (restore_body env) -∗
    (∀ a b c d x y, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      ⌜has_layout_loc c void*⌝ -∗ ⌜has_layout_loc d void*⌝ -∗
      a ↦ val_of_loc t -∗ b ↦ val_of_loc NULL_loc -∗ c ↦ val_of_loc NULL_loc -∗
      d ↦ val_of_loc NULL_loc -∗ x ↦|void*| -∗ y ↦|void*| -∗
      WPs Goto "#0" {{ restore_blocks env a b c d x y, restore_post a b c d x y Φ }}) -∗
    WP Call (Val f) [Val t; Val NULL_loc; Val NULL_loc; Val NULL_loc] {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc f) [val_of_loc t; val_of_loc NULL_loc;
      val_of_loc NULL_loc; val_of_loc NULL_loc] with "Hfn").
    - apply val_to_of_loc.
    - repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? as1 ? Ha H1]; subst.
      inversion H1 as [|b ? as2 ? Hb H2]; subst.
      inversion H2 as [|c ? as3 ? Hc H3]; subst.
      inversion H3 as [|d ? as4 ? Hd H4]; subst. inversion H4; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|x [|y [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)". iDestruct "Hlocals" as "(Hx & Hy & _)".
      iExists (restore_post a b c d x y Φ). iSplitL.
      + by iApply ("Hbody" with "[] [] [] [] Ha Hb Hc Hd Hx Hy").
      + iIntros (r) "(Ha & Hb & Hc & Hd & Hx & Hy & HΦ)". by iFrame.
  Qed.
End Restore.

Section Clear.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.
  Variable release : option E -> E -> W -> W -> Prop.

  Definition clear_post (release_old : E -> W -> W -> Prop) w err : iProp Σ :=
    (∃ after, ⌜clear_effect release_old err w after⌝ ∗ runtime after None)%I.

  Definition clear_at (release_old : E -> W -> W -> Prop) (f t : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ WP call_ptr f t {{ _, clear_post release_old w err }})%I.

  (* Only this call site of the full _PyErr_Restore function is covered.
     The three null arguments select the early return and no traceback,
     allocation or normalization code is executed. *)
  Lemma wp_restore_none env f t w err :
    fntbl_entry f (restore_body env) -∗
    set_raised_at runtime owned release (restore_set env) t -∗ runtime w err -∗
    WP Call (Val f) [Val t; Val NULL_loc; Val NULL_loc; Val NULL_loc] {{ _, clear_post (release None) w err }}.
  Proof.
    iIntros "Hfn #Hset Hw". iApply (wp_restore_frame with "Hfn").
    iIntros (a b c d x y Ha Hb Hc Hd) "Ha Hb Hc Hd Hx Hy".
    iApply wps_goto; [by rewrite /restore_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
    iApply (read_local _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply wps_goto; [by rewrite /restore_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_local _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hset" $! w err None (val_of_loc NULL_loc) with "[] Hw") as "Hcall".
    { iPureIntro. apply val_to_of_loc. }
    iApply @wp_value. iApply (wp_wand with "Hcall"). iIntros (r) "Hafter".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
    iSplitL "Hd"; first by iApply (forget_pointer with "Hd").
    by iFrame.
  Qed.

  Lemma wp__PyErr_Clear env helper restore t :
    fntbl_entry helper (impl__PyErr_Clear restore) -∗ fntbl_entry restore (restore_body env) -∗
    set_raised_at runtime owned release (restore_set env) t -∗ clear_at (release None) helper t.
  Proof.
    iIntros "#Hfn #Hrestore #Hset !>" (w err) "Hw".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_local _ _ Ha with "Ha"). iIntros "Ha".
    iApply @wp_value. iApply @wp_value. iApply @wp_value.
    iPoseProof (wp_restore_none with "Hrestore Hset Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hafter".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iFrame "Hafter". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_PyErr_Clear api helper get t release_old :
    fntbl_entry api (impl_PyErr_Clear helper get) -∗ thread_get runtime get t -∗
    clear_at release_old helper t -∗ clear_spec runtime release_old api.
  Proof.
    iIntros "#Hfn #Hget #Hclear !>" (w err) "Hw".
    iApply (wp_thread_frame with "Hfn"); try done.
    iIntros (a) "Ha". iApply wps_goto; [by rewrite /thread_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Ha"). iIntros (Ha) "Ha Hw". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hclear Hw)"). iIntros (r) "Hafter".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iFrame "Hafter". by iApply (forget_pointer with "Ha").
  Qed.
End Clear.
