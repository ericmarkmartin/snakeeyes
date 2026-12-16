From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ternary Stack StackThree BuildInput FormatAlerts.
From SnakeEyes.CPython Require Import Fields Thread FormatErrorCode.
Local Open Scope string_scope.

Record error_helpers := ErrorHelpers {
  format_make : loc;
  format_decref : loc;
  format_clear : loc;
  format_set : loc
}.

Definition error_body e :=
  impl__PyErr_FormatV (format_make e) (format_decref e) (format_clear e) (format_set e).
Definition error_blocks e (a b c d tmp : loc) :=
  subst_stmt [("tstate",val_of_loc a);("exception",val_of_loc b);("format",val_of_loc c);
      ("vargs",val_of_loc d);("string",val_of_loc tmp)] <$> f_code (error_body e).

Definition invoke_error (fn t : loc) (args : loc * format_arg * loc) :=
  Call (Val fn) [Val t; Val args.1.1; Val args.1.2.1; Val args.2].

Ltac format_jump :=
  iApply wps_goto; [by rewrite /error_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition error_stack a b c d tmp (Φ : val -> iProp Σ) r :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ d ↦|void*| ∗ tmp ↦|void*| ∗ Φ r)%I.

  Lemma wp_error_frame e fn t h f p Φ :
    fntbl_entry fn (error_body e) -∗
    (∀ a b c d tmp, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      ⌜has_layout_loc c void*⌝ -∗ ⌜has_layout_loc d void*⌝ -∗
      a ↦ val_of_loc t -∗ b ↦ val_of_loc h -∗ c ↦ val_of_loc f.1 -∗ d ↦ val_of_loc p -∗
      tmp ↦|void*| -∗ WPs Goto "#0" {{ error_blocks e a b c d tmp, error_stack a b c d tmp Φ }}) -∗
    WP invoke_error fn t (h,f,p) {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc fn)
      [val_of_loc t;val_of_loc h;val_of_loc f.1;val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - do 4 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? more ? Hb Hmore]; subst.
      inversion Hmore as [|c ? rest ? Hc Hrest]; subst.
      inversion Hrest as [|d ? remaining ? Hd Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
      iDestruct "Hlocals" as "[Htmp _]".
      iExists (error_stack a b c d tmp Φ). iSplitL.
      + by iApply ("Hbody" $! a b c d tmp with "[//] [//] [//] [//] Ha Hb Hc Hd Htmp").
      + iIntros (v) "(Ha & Hb & Hc & Hd & Htmp & HΦ)". by iFrame.
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  (* The public entry reads the thread state before clearing errors.
     Forward the original cursor and return the helper's actual result. *)
  Theorem wp_format_thread api fn get t h f p w saved (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyErr_FormatV fn get) -∗ thread_get runtime get t -∗
    runtime w saved -∗
    (runtime w saved -∗ WP invoke_error fn t (h,f,p) {{ Φ }}) -∗
    WP list_call api (h,f,p) {{ Φ }}.
  Proof.
    iIntros "Hfn Hget Hw Hcall".
    iApply (wp_three_local (void*) "exception" "format" "vargs" "tstate" with "Hfn"); try done.
    iIntros (a b c tmp Ha Hb Hc) "Ha Hb Hc Htmp".
    iApply wps_goto; [by rewrite /three_local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Htmp"). iIntros (Htmp) "Htmp Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Htmp with "Htmp"). iIntros "Htmp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "(Hcall Hw)"). iIntros (v) "Hv". iApply wps_return. iFrame "Hv".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
    by iApply (forget_pointer with "Htmp").
  Qed.
End Frame.
