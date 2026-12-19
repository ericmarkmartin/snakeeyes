From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception.
From SnakeEyes.CAPI Require Import Unary Reference Exception.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ExceptionCode Thread Indicator.

Local Open Scope string_scope.

Section Raised.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.

  (* The thread owns a strong reference precisely while its indicator is
     non-null. Opening the field permits transferring that reference and
     restoring the world with any replacement. *)
  Definition pending_ref t err : iProp Σ :=
    (∃ v, pending_cell t v ∗ exception_reference owned err v)%I.

  Definition pending_access t : iProp Σ :=
    (□ ∀ w old, runtime w old -∗ pending_ref t old ∗
      (∀ fresh, pending_ref t fresh -∗ runtime w fresh))%I.

  Lemma exception_location err v :
    exception_reference owned err v -∗ ⌜is_Some (val_to_loc v)⌝.
  Proof.
    destruct err as [e|].
    - iDestruct 1 as (p [Hv _]) "_". by iPureIntro; exists p.
    - iIntros (Hv). by iPureIntro; exists NULL_loc.
  Qed.

  Lemma wp__PyErr_GetRaisedException helper t w err :
    fntbl_entry helper impl__PyErr_GetRaisedException -∗
    pending_access t -∗ runtime w err -∗
    WP call_ptr helper t {{ v, exception_reference owned err v ∗ runtime w None }}.
  Proof.
    iIntros "Hfn #Haccess Hw".
    iDestruct ("Haccess" with "Hw") as "[Hpending Hclose]".
    iDestruct "Hpending" as (v) "[Hcell Href]".
    iDestruct (exception_location with "Href") as %[p Hv].
    iApply (wp_one_local "tstate" "exc" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_read_exception _ _ _ _ _ Ha Hv with "Ha Hcell"). iIntros "Ha Hcell".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Htmp) "Htmp".
    iApply (wps_write_exception _ _ _ _ _ _ _ _ _ Ha Hv (val_to_of_loc NULL_loc)
      with "Ha Hcell"). iIntros "Ha Hcell".
    wps_bind. iApply (wp_reference_load _ _ _ _ Htmp Hv with "Htmp"). iIntros "Htmp".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_reference _ _ _ Htmp Hv with "Htmp").
    iFrame "Href". iApply "Hclose". iExists (val_of_loc NULL_loc).
    iFrame. iPureIntro. by apply val_to_of_loc.
  Qed.

  Lemma wp_PyErr_GetRaisedException api helper get t :
    fntbl_entry api (impl_PyErr_GetRaisedException helper get) -∗
    fntbl_entry helper impl__PyErr_GetRaisedException -∗
    thread_get runtime get t -∗ pending_access t -∗ get_raised_spec runtime owned api.
  Proof.
    iIntros "#Hfn #Hhelper #Hget #Haccess !>" (w err) "Hw".
    iApply (wp_thread_forward with "Hfn Hget Hw"). iIntros "Hw".
    by iApply (wp__PyErr_GetRaisedException with "Hhelper Haccess Hw").
  Qed.
End Raised.

Definition set_raised_blocks xdec (a b tmp : loc) :=
  subst_stmt [("tstate", val_of_loc a); ("exc", val_of_loc b); ("old_exc", val_of_loc tmp)]
    <$> f_code (impl__PyErr_SetRaisedException xdec).

Section SetFrame.
  Context `{!refinedcG Σ}.

  Definition set_raised_post a b tmp (Φ : val -> iProp Σ) r : iProp Σ :=
    (a ↦|void*| ∗ b ↦|void*| ∗ tmp ↦|void*| ∗ Φ r)%I.

  Lemma wp_set_raised_frame helper xdec t v p Φ :
    val_to_loc v = Some p ->
    fntbl_entry helper (impl__PyErr_SetRaisedException xdec) -∗
    (∀ a b tmp, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      a ↦ val_of_loc t -∗ b ↦ v -∗ tmp ↦|void*| -∗
      WPs Goto "#0" {{ set_raised_blocks xdec a b tmp, set_raised_post a b tmp Φ }}) -∗
    WP Call (Val helper) [Val t; Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc helper) [val_of_loc t; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_loc_length _ (ex_intro _ _ Hv))|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Htmp _]".
      iExists (set_raised_post a b tmp Φ). iSplitL.
      + by iApply ("Hbody" with "[] [] Ha Hb Htmp").
      + iIntros (r) "(Ha & Hb & Htmp & HΦ)". by iFrame.
  Qed.

  Lemma wp_raise_frame api helper get v p Φ :
    val_to_loc v = Some p ->
    fntbl_entry api (impl_PyErr_SetRaisedException helper get) -∗
    (∀ a tmp, ⌜has_layout_loc a void*⌝ -∗ a ↦ v -∗ tmp ↦|void*| -∗
      WPs Goto "#0" {{ local_blocks (impl_PyErr_SetRaisedException helper get)
        "exc" "tstate" a tmp, local_post a tmp Φ }}) -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_loc_length _ (ex_intro _ _ Hv))|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Htmp _]".
      iExists (local_post a tmp Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Htmp").
      + iIntros (r) "(Ha & Htmp & HΦ)". by iFrame.
  Qed.

  (* The generated store preserves the pointer's exact encoding. The
     old value is loaded before the store, then passed to Py_XDECREF
     after the replacement is already visible in the thread. *)
  Lemma wp_replace_pending_cell helper xdec t u v q p (Q : iProp Σ) :
    val_to_loc u = Some q -> val_to_loc v = Some p ->
    fntbl_entry helper (impl__PyErr_SetRaisedException xdec) -∗
    pending_cell t u -∗
    (pending_cell t v -∗ WP Call (Val xdec) [Val u] {{ _, Q }}) -∗
    WP Call (Val helper) [Val t; Val v] {{ _, Q }}.
  Proof.
    iIntros (Hu Hv) "Hfn Hcell Hdec".
    iApply (wp_set_raised_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a b tmp Ha Hb) "Ha Hb Htmp".
    iApply wps_goto; [by rewrite /set_raised_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_read_exception _ _ _ _ _ Ha Hu with "Ha Hcell"). iIntros "Ha Hcell".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); first exact (val_to_loc_length _ (ex_intro _ _ Hu)).
    iIntros (Htmp) "Htmp". wps_bind.
    iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wps_write_exception _ _ _ _ _ _ _ _ _ Ha Hu Hv with "Ha Hcell"). iIntros "Ha Hcell".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_reference_load _ _ _ _ Htmp Hu with "Htmp"). iIntros "Htmp".
    iApply (wp_cast_loc _ _ q); first done. iNext.
    iPoseProof ("Hdec" with "Hcell") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hafter".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_reference _ _ _ Hb Hv with "Hb").
    iSplitL "Htmp"; first by iApply (forget_reference _ _ _ Htmp Hu with "Htmp").
    done.
  Qed.
End SetFrame.

Section Replace.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.
  Variable release : option E -> E -> W -> W -> Prop.

  Definition set_raised_at (helper t : loc) : iProp Σ :=
    (□ ∀ w old fresh v, exception_reference owned fresh v -∗ runtime w old -∗
      WP Call (Val helper) [Val t; Val v] {{ _, ∃ after,
        ⌜clear_effect (release fresh) old w after⌝ ∗ runtime after fresh }})%I.

  (* Install the replacement before the old reference can be released.
     A finalizer therefore sees [fresh] as the pending exception. *)
  Lemma wp_replace_pending helper xdec t w old fresh v (Q : iProp Σ) :
    fntbl_entry helper (impl__PyErr_SetRaisedException xdec) -∗ pending_access runtime owned t -∗
    exception_reference owned fresh v -∗ runtime w old -∗
    (∀ u, exception_reference owned old u -∗ runtime w fresh -∗
      WP Call (Val xdec) [Val u] {{ _, Q }}) -∗
    WP Call (Val helper) [Val t; Val v] {{ _, Q }}.
  Proof.
    iIntros "Hfn #Haccess Hnew Hw Hdec".
    iDestruct (exception_location with "Hnew") as %[p Hv].
    iDestruct ("Haccess" with "Hw") as "[Hpending Hclose]".
    iDestruct "Hpending" as (u) "[Hcell Hold]".
    iDestruct (exception_location with "Hold") as %[q Hu].
    iApply (wp_replace_pending_cell _ _ _ _ _ _ _ Q Hu Hv with "Hfn Hcell").
    iIntros "Hcell". iApply ("Hdec" with "Hold"). iApply "Hclose". iExists v. by iFrame.
  Qed.

  Lemma wp__PyErr_SetRaisedException helper xdec t :
    fntbl_entry helper (impl__PyErr_SetRaisedException xdec) -∗ pending_access runtime owned t -∗
    decref_spec runtime owned (λ e next, release next e) xdec -∗ set_raised_at helper t.
  Proof.
    iIntros "#Hfn #Haccess #Hdec !>" (w old fresh v) "Hnew Hw".
    iApply (wp_replace_pending with "Hfn Haccess Hnew Hw"). iIntros (u) "Hold Hw".
    iApply (wp_wand with "(Hdec Hold Hw)"). iIntros (ignored) "Hafter". by destruct old.
  Qed.

  Lemma wp_set_on_current api helper get t w old v p (Q : iProp Σ) :
    val_to_loc v = Some p ->
    fntbl_entry api (impl_PyErr_SetRaisedException helper get) -∗
    thread_get runtime get t -∗ runtime w old -∗
    (runtime w old -∗ WP Call (Val helper) [Val t; Val v] {{ _, Q }}) -∗
    WP Call (Val api) [Val v] {{ _, Q }}.
  Proof.
    iIntros (Hv) "Hfn #Hget Hw Hset".
    iApply (wp_raise_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Htmp"). iIntros (Htmp) "Htmp Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_local _ _ Htmp with "Htmp"). iIntros "Htmp".
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hset Hw)"). iIntros (r) "Hafter".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iFrame "Hafter". iSplitL "Ha"; last by iApply (forget_pointer with "Htmp").
    by iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.

  Lemma wp_set_on_thread api helper get t w old fresh v (Q : iProp Σ) :
    fntbl_entry api (impl_PyErr_SetRaisedException helper get) -∗
    thread_get runtime get t -∗ exception_reference owned fresh v -∗ runtime w old -∗
    (exception_reference owned fresh v -∗ runtime w old -∗
      WP Call (Val helper) [Val t; Val v] {{ _, Q }}) -∗
    WP Call (Val api) [Val v] {{ _, Q }}.
  Proof.
    iIntros "Hfn #Hget Hnew Hw Hset".
    iDestruct (exception_location with "Hnew") as %[p Hv].
    iApply (wp_set_on_current _ _ _ _ _ _ _ _ Q Hv with "Hfn Hget Hw").
    by iApply ("Hset" with "Hnew").
  Qed.

  Lemma wp_PyErr_SetRaisedException api helper get t :
    fntbl_entry api (impl_PyErr_SetRaisedException helper get) -∗
    thread_get runtime get t -∗ set_raised_at helper t -∗ set_raised_spec runtime owned release api.
  Proof.
    iIntros "#Hfn #Hget #Hset !>" (w old fresh v) "Hnew Hw".
    iApply (wp_set_on_thread with "Hfn Hget Hnew Hw"). iIntros "Hnew Hw".
    by iApply ("Hset" with "Hnew Hw").
  Qed.
End Replace.

(* An exception reference is a strong reference to its instance. This
   lets the exception helpers use exactly the same decref implementation
   and finalizer relation as ordinary objects. *)
Lemma decref_for_instances `{!refinedcG Σ} {W O E : Type}
    (runtime : W -> option E -> iProp Σ) (owned : loc -> O -> iProp Σ)
    (release : O -> option E -> W -> W -> Prop) (instance : E -> O) f :
  decref_spec runtime owned release f -∗
  decref_spec runtime (λ p e, owned p (instance e)) (λ e, release (instance e)) f.
Proof.
  iIntros "#Hdec !>" (v obj w err) "Href Hw".
  destruct obj as [e|].
  - by iApply ("Hdec" $! v (Some (instance e)) w err with "Href Hw").
  - by iApply ("Hdec" $! v None w err with "Href Hw").
Qed.
