From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration IteratorObjects IteratorDispatch.
From SnakeEyes.CAPI Require Import Unary Stack Protocol Iteration Reference.
From SnakeEyes.CPython Require Import SearchFrame IterSearchCalls GetIterCode TypeError
  GetIterFrame GetIterBranches GetIterValidate GetIterReject.

Local Open Scope string_scope.

Section Slot.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable m : iteration_protocol W O S E.
  Variable code : S -> addr.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned cursor_ref : loc -> O -> iProp Σ.
  Variable e : getiter_symbols.
  Variable k : iteration_kind.
  Local Notation caps := (features (iterator_objects m)).
  Local Notation lookup := (iteration_slot m).
  Local Notation post := (get_iter_post runtime receiver cursor_ref caps lookup (iterator_route m) k).

  Definition iterator_callbacks : iProp Σ :=
    (□ ∀ p x w s, ⌜lookup k w x = Some s⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_ptr (fn_loc (code s)) p {{ v, receiver p x ∗
        object_post runtime owned (call_iterator m k s x w) v }})%I.

  (* A validated new reference may carry a stronger iterator invariant
     than an arbitrary object returned by the callback. *)
  Definition mark_cursor : iProp Σ :=
    (□ ∀ r y w, ⌜iterator_valid m k w y = true⌝ -∗ owned r y -∗ runtime w None -∗
      cursor_ref r y ∗ runtime w None)%I.

  Definition bad_iterator_report : iProp Σ :=
    (□ ∀ r y w, ⌜iterator_valid m k w y = false⌝ -∗ owned r y -∗ runtime w None -∗
      type_error_fields (gi_error e) (gi_bad e) (invalid_iterator_text k) r
        (owned r y ∗ ∃ reason after, ⌜iteration_failure m (InvalidIterator k y) w reason after⌝ ∗
          runtime after (Some reason)))%I.

  Definition drop_invalid_iterator : iProp Σ :=
    (□ ∀ r y w reason, owned r y -∗ runtime w (Some reason) -∗
      WP call_ptr (gi_decref e) r {{ _, ∃ after,
        ⌜release_iterator m y (Some reason) w after⌝ ∗ runtime after (Some reason) }})%I.

  Definition iterator_validation : iProp Σ :=
    (fntbl_entry (te_type (gi_error e)) impl_Py_TYPE ∗ scan_live runtime owned ∗
      check_spec caps runtime owned (iter_check k) (gi_check e) ∗ mark_cursor ∗
      bad_iterator_report ∗ drop_invalid_iterator)%I.

  Lemma wps_gi_validating f p x w s r y mid :
    lookup k w x = Some s -> call_iterator m k s x w (Returned y) mid ->
    has_layout_loc (gi_res f) void* -> r.2 <> 0 ->
    iterator_validation -∗ receiver p x -∗ owned r y -∗ runtime mid None -∗
    gi_idle f -∗ gi_temporaries f -∗ gi_res f ↦ val_of_loc r -∗
    WPs gi_validate e k f {{gi_blocks e k f, gi_post f (post p x w)}}.
  Proof.
    iIntros (Hs Hcall Hr Hnz) "(#Htype & #Hlive & #Hcheck & #Hmark & #Hbad & #Hdrop)
      Hp Hy Hw Hidle Htmp Hr".
    iDestruct ("Hlive" with "Hy Hw") as "(#Hbounds & Hy & Hw)".
    rewrite /gi_validate. wps_bind.
    iApply (wp_gi_guard _ _ _ _ _ _ _ _ _ _ Hr with "Hcheck Hbounds Hy Hw Hr");
      first by intros ->.
    iIntros "Hy Hw Hr".
    destruct (supports (iter_check k) (caps mid y)) eqn:Hvalid.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto (gi_label k "#6" "#2"))); first by destruct k. iNext.
      iApply (wps_gi_return _ _ _ _ _ _ Hr (val_to_of_loc r) with "Hidle Htmp Hr").
      iDestruct ("Hmark" with "[] Hy Hw") as "[Hy Hw]"; first done.
      iFrame "Hp". iExists (Returned y), mid. iSplit.
      + iPureIntro. by apply (selected_success m k x s w y mid Hs).
      + iFrame "Hw". iExists r. iFrame "Hy". by iPureIntro; split; first apply val_to_of_loc.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof ("Hbad" with "[] Hy Hw") as "Hfields"; first done.
      iApply (wps_gi_reject _ _ _ _ _ _ Hr with "Htype Hfields Hidle Htmp Hr").
      iIntros "[Hy Hfailure]". iDestruct "Hfailure" as (reason pending Hbad) "Hw".
      iApply (wp_wand with "(Hdrop Hy Hw)"). iIntros (unused) "Hafter".
      iDestruct "Hafter" as (after Hrelease) "Hw".
      iFrame "Hp". iExists (Raised reason), after. iSplit.
      + iPureIntro. apply (selected_error m k x s w reason after Hs).
        right. by exists y, mid, pending.
      + iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.

  Lemma wps_gi_slot f p x w s :
    has_layout_loc (gi_obj f) void* -> lookup k w x = Some s ->
    iterator_callbacks -∗ iterator_validation -∗ receiver p x -∗ runtime w None -∗
    gi_ready f p (Some (code s)) -∗
    WPs gi_invoke e k f {{gi_blocks e k f, gi_post f (post p x w)}}.
  Proof.
    iIntros (Ha Hs) "#Hcallbacks #Hvalidate Hp Hw (Ha & Ht & [%Hslot Hslot] & Hr & Htmp)".
    rewrite /gi_invoke. wps_bind. iApply wp_call_bind.
    iApply (wp_last_pointer _ _ _ Hslot with "Hslot"). iIntros "Hslot". simpl.
    iApply (wp_last_pointer _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hcallbacks" $! p x w s with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hp Hresult]".
    iDestruct "Hresult" as (result mid Hcall) "Hnew".
    destruct result as [y|reason].
    - iDestruct "Hnew" as "[Hy Hw]". iDestruct "Hy" as (r [Hv Hnz]) "Hy".
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
      iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
      iIntros (Hr) "Hr".
      by iApply (wps_gi_validating _ _ _ _ _ _ _ _ Hs Hcall Hr Hnz
        with "Hvalidate Hp Hy Hw [$Ha $Hslot $Ht] Htmp Hr").
    - iDestruct "Hnew" as "[%Hv Hw]".
      iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hr) "Hr".
      iApply (wps_gi_failed _ _ _ _ _ Hr Hv with "[$Ha $Hslot $Ht] Htmp Hr").
      iFrame "Hp". iExists (Raised reason), mid. iSplit; last by iFrame.
      iPureIntro. by apply (selected_error m k x s w reason mid Hs); left.
  Qed.
End Slot.
