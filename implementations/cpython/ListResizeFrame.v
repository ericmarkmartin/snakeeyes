From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack.
From SnakeEyes.CPython Require Import GCMalloc ListAppendCode ListCells ListGrowth ListTake.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record resize_symbols := {
  resize_api : loc; resize_check_shared : loc; resize_realloc : loc;
  resize_error : loc; resize_dec : loc; resize_dealloc : loc; resize_immortal : loc
}.

Definition resize_body env e :=
  impl_list_resize (resize_error e) (resize_realloc e) (append_set_size env)
    (append_size env) (resize_check_shared e).

Record resize_frame := ResizeFrame {
  rf_self : loc; rf_new : loc; rf_bytes : loc; rf_cap : loc;
  rf_items : loc; rf_growth : loc
}.

Definition resize_blocks env e f :=
  subst_stmt [("self", val_of_loc (rf_self f)); ("newsize", val_of_loc (rf_new f));
    ("target_bytes", val_of_loc (rf_bytes f)); ("allocated", val_of_loc (rf_cap f));
    ("items", val_of_loc (rf_items f)); ("new_allocated", val_of_loc (rf_growth f))]
      <$> f_code (resize_body env e).

Ltac resize_jump :=
  iApply wps_goto;
    [rewrite /resize_blocks lookup_fmap /resize_body; cbn [impl_list_resize f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section ResizeFrame.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  Definition resize_entries env e : iProp Σ :=
    (fntbl_entry (resize_api e) (resize_body env e) ∗
     fntbl_entry (resize_check_shared e) impl_ensure_shared_on_resize ∗
     fntbl_entry (append_size env) impl_Py_SIZE ∗
     fntbl_entry (append_set_size env) impl_Py_SET_SIZE)%I.

  Definition list_header p base n cap : iProp Σ :=
    (list_size_cell p n ∗ list_capacity p cap ∗ list_items p base)%I.

  Definition resize_report e R :=
    (WP Call (Val (resize_error e)) [] {{ _, R }})%I.

  Definition resize_effect e R K (q : loc) : iProp Σ :=
    if decide (q = NULL_loc) then resize_report e R else (loc_in_bounds q 0 ∗ K q)%I.

  (* The oversized path never invokes PyMem_Realloc. Both forms of
     failure must run PyErr_NoMemory and leave the original list intact. *)
  Definition resize_request e base m R K : iProp Σ :=
    if decide (fits_slots m) then
      (∀ v, ⌜val_to_Z v u64 = Some (m * 8)%Z⌝ -∗
        WP call_index (resize_realloc e) base v {{ malloc_result (resize_effect e R K) }})%I
    else resize_report e R.

  Definition resize_change p base n cap after R K v : iProp Σ :=
    ((⌜v = i2v (-1) i32⌝ ∗ list_header p base n cap ∗ R) ∨
     (⌜v = i2v 0 i32⌝ ∗ ∃ fresh, list_header p fresh (n+1) after ∗ K fresh))%I.

  Definition list_resize_result p base n :=
    resize_change p base n n (grown_slots (n+1)).

  Definition resize_post f (Φ : val -> iProp Σ) v :=
    (rf_self f ↦|void*| ∗ rf_new f ↦|it_layout i64| ∗ rf_bytes f ↦|it_layout u64| ∗
     rf_cap f ↦|it_layout i64| ∗ rf_items f ↦|void*| ∗ rf_growth f ↦|it_layout u64| ∗ Φ v)%I.

  Lemma wp_ensure_shared_on_resize api p :
    fntbl_entry api impl_ensure_shared_on_resize -∗
    WP call_ptr api p {{ _, emp }}.
  Proof.
    iIntros "Hfn". iApply (wp_pointer_blocks "self" with "Hfn"); try done.
    iIntros (a Ha) "Ha". iApply wps_goto; first done. iNext.
    rewrite /subst_stmt /subst_l /subst /=. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). done.
  Qed.

  Lemma wp_resize_frame env e p v x Φ :
    val_to_Z v i64 = Some x -> fntbl_entry (resize_api e) (resize_body env e) -∗
    (∀ f, ⌜has_layout_loc (rf_self f) void*⌝ -∗ ⌜has_layout_loc (rf_new f) (it_layout i64)⌝ -∗
      rf_self f ↦ val_of_loc p -∗ rf_new f ↦ v -∗ rf_bytes f ↦|it_layout u64| -∗
      rf_cap f ↦|it_layout i64| -∗ rf_items f ↦|void*| -∗ rf_growth f ↦|it_layout u64| -∗
      WPs Goto "#0" {{ resize_blocks env e f, resize_post f Φ }}) -∗
    WP call_index (resize_api e) p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc (resize_api e)) [val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|z [|m [|i [|c [|? ?]]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hz & Hm & Hi & Hc & _)".
      set f := ResizeFrame a b z m i c. iExists (resize_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [] Ha Hb Hz Hm Hi Hc").
      + iIntros (r) "(Ha & Hb & Hz & Hm & Hi & Hc & HΦ)". by iFrame.
  Qed.
End ResizeFrame.
