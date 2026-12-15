From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListRepeatSlot ListRepeatModel ListRepeatReturn ListDeleteCounts ListRepeatClear
  ListClearFrame ListResizeFrame ListCells RepeatProbe ListRepeatFrame ListRepeatGuard
  ListRepeatReserve ListRepeatRoute ListRepeatCode ListRoots
  ListRepeatApi BulkCounts ListRegion ListRepeatGrow ListRepeatRuntime.
From SnakeEyes.Examples.Sequence Require Import Code.

Local Open Scope Z_scope.

Section Client.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable empty : Id.
  Variable other : sequence_ops (sequence_world Id) Id loc.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation ops := (product_ops effects (max_int i64) empty other).
  Local Notation output := (sequence_result runtime receiver owned).

  Local Notation service := (repeat_support token γ η ptr outside resident reserve effects).
  Local Notation input := (repeat_input token γ η ptr outside resident reserve).
  Local Notation support := (repeat_services token γ η ptr outside resident reserve effects).

  Theorem wp_client_irepeat_list env r l c check copy e client api size table fn
      p iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry client (impl_client_irepeat api) -∗
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗ support env r l c check copy items n -∗
    receiver p x -∗ input w items n -∗
    WP call_index client p iv {{ v, list_repeat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (RepeatBy n) w) v }}.
  Proof.
    iIntros (Hi Hrow Hcls) "Hclient Hapi Hget Hpath Hslot Hchecks Hnew Hservice Hp Hw".
    iApply (wp_forward_index client api p iv n _ Hi with "Hclient").
    by iApply (wp_PySequence_InPlaceRepeat_list token γ η ptr outside resident reserve
      effects empty other env r l c check copy e api size table fn p iv n w x header items
      Hi Hrow Hcls with "Hapi Hget Hpath Hslot Hchecks Hnew Hservice Hp Hw").
  Qed.

  Theorem wp_client_irepeat_clear l c e client api size table fn
      p iv n w x header items :
    val_to_Z iv i64 = Some n -> n ≤ 0 ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry client (impl_client_irepeat api) -∗
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗ service l c items n emp%I -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, list_repeat_path ptr effects table fn ∗
      receiver p x ∗ optional_ref owned (Some x) v ∗
      ∃ after, ⌜drain_items effects (rev items)
          (put_payload w x header (Published ListPayload [])) after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hi Hn Hrow Hcls) "Hclient Hapi Hget Hpath Hslot Hchecks Hnew Hservice Hp Hw".
    iApply (wp_forward_index client api p iv n _ Hi with "Hclient").
    iPoseProof (wp_PySequence_InPlaceRepeat_early token γ η ptr outside resident reserve
      effects empty other e api l c size table fn p iv n w x header items Hi Hrow Hcls
      ltac:(right; left; lia) with "Hapi Hget Hpath Hslot Hchecks Hnew Hservice Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ [$ Hresult]]".
    iDestruct "Hresult" as (out after Hstep) "Hdone".
    apply (proj1 (repeat_clear effects (max_int i64) empty other w x header items n
      out after Hn Hrow Hcls)) in Hstep as [-> Hdrain].
    iDestruct "Hdone" as "[$ Hw]". iExists after. by iFrame.
  Qed.

  Theorem wp_client_irepeat_positive env r l c check copy e client api size table fn
      p iv n w x header items :
    val_to_Z iv i64 = Some n -> 0 < n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry client (impl_client_irepeat api) -∗
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗ support env r l c check copy items n -∗
    receiver p x -∗ input w items n -∗
    WP call_index client p iv {{ v, list_repeat_path ptr effects table fn ∗
      receiver p x ∗
      ((optional_ref owned (Some x) v ∗
        runtime (put_payload w x header (Published ListPayload (repeat_items n items))) None) ∨
       (optional_ref owned None v ∗ ∃ err after,
         ⌜1 < n ∧ items ≠ [] ∧ on_build_error effects AllocationFailed w err after⌝ ∗
         runtime after (Some err))) }}.
  Proof.
    iIntros (Hi Hn Hrow Hcls) "Hclient Hapi Hget Hpath Hslot Hchecks Hnew Hservice Hp Hw".
    iPoseProof (wp_client_irepeat_list env r l c check copy e client api size table fn p iv n
      w x header items Hi Hrow Hcls with
      "Hclient Hapi Hget Hpath Hslot Hchecks Hnew Hservice Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ [$ Hresult]]".
    iDestruct "Hresult" as (out after Hstep) "Hdone".
    have Hfamily : product_family effects w x (RepeatBy n) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    apply (proj1 (dispatch_product effects (max_int i64) empty other w ListPayload InPlace
      x (RepeatBy n) out after Hfamily)) in Hstep as (values & _ & Hresult).
    destruct out as [y|err].
    - destruct Hresult as (_ & -> & h & old & result & Hrow' &
        (left & (h' & Hin) & ->) & Hafter).
      rewrite Hrow in Hrow', Hin. injection Hrow' as <- <-. injection Hin as <- <-.
      rewrite (proj2 (Z.leb_gt _ _) Hn) in Hafter. cbn zeta in Hafter.
      subst after. by iLeft.
    - destruct Hresult as [Hneeded Hfailed].
      rewrite /= (empty_stored effects w ListPayload x items (ex_intro _ header Hrow)) in Hneeded.
      apply andb_true_iff in Hneeded as [Hgt Hfull]. apply Z.ltb_lt in Hgt.
      iRight. iDestruct "Hdone" as "[$ Hw]". iExists err, after. iFrame.
      iPureIntro. split; first done. split; last done. by intros ->.
  Qed.
End Client.
