From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction Memory SequenceStorage.
From SnakeEyes.CAPI Require Import Construction Reference Ternary Status.
From SnakeEyes.CPython Require Import FeatureSizes IndexedCode IndexBounds IndexError
  IndexRead UnsignedIndex ListSetFrame ListSetError ListSet ListVacant ListNewServices.

Local Open Scope Z_scope.

Section Fill.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ptr : O -> loc.
  Variable shell : O -> list (option O) -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation building := (list_building token ptr shell).
  Local Notation post := (fill_post model runtime building ListPayload).
  Local Notation release := (λ x (_ : option E), release_item (arrays model) x).

  (* Only the ownership and graph update are needed here. The physical
     check, exchange and release are all carried out by the C body. *)
  Definition list_install :=
    (□ ∀ x slots i y old q w, ⌜at_index slots i = Some old⌝ -∗
      shell x slots -∗ optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None ==∗
      ∃ mid, ⌜q = ptr y ∧ install model ListPayload x (replace_at slots i (Some y)) w mid⌝ ∗
        shell x (replace_at slots i (Some y)) ∗ optional_ref owned old (slot_value ptr old) ∗
        runtime mid None)%I.

  Definition list_invalid env msg :=
    assignment_setter_post runtime env msg (list_build_error model runtime InvalidSlot).

  Lemma wp_PyList_SetItem_private env msg xdec api p iv q x slots i y w :
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry api (setitem_body env msg xdec) -∗ array_checks env -∗
    valid_index_at (idx_valid env) i -∗ decref_spec runtime owned release xdec -∗
    assignment_globals runtime env msg -∗ list_invalid env msg -∗ list_install -∗
    building ListPayload p x slots -∗ optional_ref owned (Some y) (val_of_loc q) -∗
    runtime w None -∗ WP call_three api p iv q {{ post p x slots i y w }}.
  Proof.
    iIntros (Hiv) "#Ha #Hchecks #Hguard #Hdrop #Hglobal #Herror #Hinstall Hb Hy Hw".
    iDestruct "Hb" as "(%Hp & Hshell & Htype & Hdata)".
    iDestruct "Htype" as (t flags Hflag) "[Htype Hflags]".
    iDestruct "Hdata" as (base) "[Hheader Hslots]".
    iApply (wp_PyList_SetItem_raw env msg xdec api p t flags base (length slots) _ _ _ _ _
      Hflag Hiv ltac:(lia) with "Ha Hchecks Hguard Htype Hflags Hheader").
    rewrite /setitem_step. have Hbounds := at_index_none slots i.
    destruct (at_index slots i) as [old|] eqn:Hindex.
    - have Hhit : in_range i (length slots) = true by destruct (in_range i (length slots)); naive_solver.
      rewrite Hhit.
      iDestruct (builder_slots_replace _ _ _ _ _ _ y Hindex with "Hslots")
        as "(%Hslot & Hold & Hclose)".
      iExists (default NULL_loc (ptr <$> old)), (slot_value ptr old). iFrame "Hold".
      iSplit; first by iPureIntro; split; first apply slot_pointer.
      iIntros "Hq Htype Hflags Hheader". iApply fupd_wp.
      iMod ("Hinstall" $! x slots i y old q w with "[] Hshell Hy Hw")
        as (mid [-> Hinstall]) "(Hshell & Hold & Hw)"; first done.
      iModIntro. iPoseProof ("Hdrop" with "Hold Hw") as "Hrelease".
      iApply (wp_wand with "Hrelease"). iIntros (v) "Hafter".
      iDestruct "Hafter" as (after Hreleased) "Hw".
      iExists (replace_at slots i (Some y)), (Returned tt), after.
      iSplit.
      { iPureIntro. eapply Filled; [exact Hindex|exact Hinstall|]. by destruct old. }
      iSplitR "Hw"; last by iFrame.
      iSplit; first done. iFrame "Hshell". iSplitL "Htype Hflags".
      { iExists t, flags. by iFrame. }
      iExists base. rewrite (replace_at_length _ _ (Some y) _ Hindex).
      iFrame "Hheader". by iApply "Hclose".
    - rewrite (proj1 Hbounds eq_refl). iIntros "Htype Hflags Hheader".
      iPoseProof ("Hdrop" with "Hy Hw") as "Hrelease".
      iApply (wp_wand with "Hrelease"). iIntros (v) "Hmid".
      iDestruct "Hmid" as (mid Hreleased) "Hw".
      iPoseProof (wp_assignment_error with "Hglobal Herror Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "Hafter".
      iDestruct "Hafter" as (err after Hfailure) "Hw".
      iExists slots, (Raised err), after. iSplit.
      { iPureIntro. eapply Refused with InvalidSlot; [done|by left|]. by exists mid. }
      iSplitR "Hw"; last by iFrame.
      iSplit; first done. iFrame "Hshell". iSplitL "Htype Hflags".
      { iExists t, flags. by iFrame. }
      iExists base. by iFrame.
  Qed.

  Definition list_fill_entries env msg xdec api :=
    (fntbl_entry api (setitem_body env msg xdec) ∗ array_checks env ∗
      decref_spec runtime owned release xdec ∗ assignment_globals runtime env msg ∗
      list_invalid env msg ∗ list_install)%I.

  Lemma wp_PyList_Fill_nonnegative env msg xdec api p iv q x slots i y w :
    0 ≤ i -> val_to_Z iv ssize_t = Some i ->
    list_fill_entries env msg xdec api -∗ fntbl_entry (idx_valid env) impl_valid_index -∗
    building ListPayload p x slots -∗ optional_ref owned (Some y) (val_of_loc q) -∗
    runtime w None -∗ WP call_three api p iv q {{ post p x slots i y w }}.
  Proof.
    iIntros (Hi Hiv) "(Ha & Hchecks & Hdrop & Hglob & Herr & Hinstall) Hv Hb Hy Hw".
    iApply (wp_PyList_SetItem_private _ _ _ _ _ _ _ _ _ _ _ _ Hiv
      with "Ha Hchecks [Hv] Hdrop Hglob Herr Hinstall Hb Hy Hw").
    by iApply (wp_valid_index_nonnegative with "Hv").
  Qed.

  Theorem wp_PyList_Fill env msg xdec api :
    list_fill_entries env msg xdec api -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    fill_spec model runtime owned building ListPayload api.
  Proof.
    iIntros "(#Ha & #Hchecks & #Hdrop & #Hglob & #Herr & #Hinstall) Hv".
    iPoseProof (wp_unsigned_index with "Hv") as "#Hguard".
    iIntros "!>" (p iv q x slots i y w Hiv) "Hb Hy Hw".
    iApply (wp_PyList_SetItem_private _ _ _ _ _ _ _ _ _ _ _ _ Hiv
      with "Ha Hchecks [] Hdrop Hglob Herr Hinstall Hb Hy Hw"). by iApply "Hguard".
  Qed.
End Fill.
