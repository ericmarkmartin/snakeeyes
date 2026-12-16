From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Binary.
From SnakeEyes.CPython Require Import WideCharCode WideCharFrame ReserveCells IntegerCell.

Local Open Scope string_scope.

Definition wchar_export e (alloc : bool) :=
  if alloc then impl_PyUnicode_AsWideCharString
    (wc_value e) (wc_embedded e) (wc_file e) (wc_wrong e) (wc_nomemory e)
    (wc_set e) (wc_free e) (wc_malloc e) (wc_feature e) (wc_type e) (wc_bad e)
    (wc_copy e) (wc_length e) (wc_strlen e)
  else impl_PyUnicode_AsWideChar (wc_file e) (wc_wrong e) (wc_feature e)
    (wc_type e) (wc_bad e) (wc_copy e) (wc_length e).

(* On the caller-buffer path x stores the capacity. On the allocating
   path x stores the result pointer. Both frames use y for the count. *)
Record wide_call := WideCall { wa_text : loc; wa_out : loc; wa_x : loc; wa_y : loc }.

Definition wa_blocks e f alloc :=
  let fn := wchar_export e alloc in
  let slots := [wa_text f; wa_out f; wa_x f; wa_y f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Section Call.
  Context `{!refinedcG Σ}.

  Definition wa_post f (alloc : bool) (Φ : val -> iProp Σ) r :=
    (wa_text f ↦|void*| ∗ wa_out f ↦|void*| ∗ wa_x f ↦|if alloc then void* else it_layout i64| ∗
     wa_y f ↦|it_layout i64| ∗ Φ r)%I.

  Definition wa_args f (alloc : bool) h p cap :=
    (pointer_word (wa_text f) h ∗ pointer_word (wa_out f) p ∗
      (if alloc then wa_x f ↦|void*| else integer_field (wa_x f) i64 cap) ∗
      wa_y f ↦|it_layout i64|)%I.

  Lemma wa_forget f alloc h p cap Φ r :
    wa_args f alloc h p cap -∗ Φ r -∗ wa_post f alloc Φ r.
  Proof.
    iIntros "(Ha & Hb & Hx & Hy) HΦ".
    iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hb") as "Hb".
    destruct alloc; first by iFrame. iDestruct (forget_integer with "Hx") as "Hx". by iFrame.
  Qed.

  Lemma wp_wchar_frame e api h p v cap Φ :
    val_to_Z v i64 = Some cap -> fntbl_entry api (wchar_export e false) -∗
    (∀ f, wa_args f false h p cap -∗
      WPs Goto "#0" {{ wa_blocks e f false, wa_post f false Φ }}) -∗
    WP wide_transfer api h p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h; val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? rem ? Hb Hrem]; subst.
      inversion Hrem as [|x ? next ? Hx Hnext]; subst. inversion Hnext; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|y [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hx & _)". iDestruct "Hlocals" as "[Hy _]".
      set f := WideCall a b x y. iExists (wa_post f false Φ). iSplitL.
      + iApply ("Hbody" $! f with "[-]"). iFrame "Hy". iSplitL "Ha"; first by iFrame.
        iSplitL "Hb"; first by iFrame. iSplit; first done. iExists v. by iFrame.
      + iIntros (r) "(Ha & Hb & Hx & Hy & HΦ)". rewrite /f /=. by iFrame.
  Qed.

  Lemma wp_wchar_string_frame e api h p Φ :
    fntbl_entry api (wchar_export e true) -∗
    (∀ f, wa_args f true h p 0 -∗
      WPs Goto "#0" {{ wa_blocks e f true, wa_post f true Φ }}) -∗
    WP call_pair api h p {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h; val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? rem ? Hb Hrem]; subst. inversion Hrem; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|x [|y [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hx & Hy & _)".
      set f := WideCall a b x y. iExists (wa_post f true Φ). iSplitL.
      + iApply ("Hbody" $! f with "[-]"). iFrame "Hx Hy". iSplitL "Ha"; by iFrame.
      + iIntros (r) "(Ha & Hb & Hx & Hy & HΦ)". rewrite /f /=. by iFrame.
  Qed.
End Call.
