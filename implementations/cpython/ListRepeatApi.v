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
  ListRepeatReserve ListRepeatRoute ListRepeatCode ListRoots.

Local Open Scope Z_scope.

Section Repetition.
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

  Local Notation runtime_at := (list_runtime_at token γ η ptr outside resident reserve).
  Local Notation open_at := (list_open_at token γ η ptr outside resident).
  Local Notation pending := (deletion_state token γ η ptr outside resident).
  Local Notation clear_support := (repeat_clear_entries token γ η ptr outside resident
    reserve effects).

  Definition repeat_extension_with (state : iProp Σ) l w x header items n :=
    (∀ pool, repeat_retain l -∗ receiver (ptr x) x -∗
      state -∗ stored_list token ptr x header items -∗
      reserve pool None -∗ repeat_growth l (ptr x) (length items) n
        (output (ptr x) x (combine_sequence ops InPlace x (RepeatBy n) w)))%I.

  Definition repeat_extension l w x header items n :=
    repeat_extension_with (pending w x header items) l w x header items n.

  Definition repeat_extension_at roots l w x header items n :=
    repeat_extension_with (open_at roots w x header items) l w x header items n.

  (* Ask for exactly the branch entered by the locked routine. *)
  Definition repeat_support l c (items : list Id) (n : Z) (extend : iProp Σ) : iProp Σ :=
    let len := Z.of_nat (length items) in
    if decide (len = 0 ∨ n = 1) then emp%I
    else if decide (n < 1) then
      (⌜∀ z w, on_item_release effects z w w⌝ ∗ clear_support l c)%I
    else if decide (len*n > max_int i64) then repeat_exhausted effects reserve l
    else extend.

  Lemma repeat_support_at roots l c w x header items n :
    repeat_support l c items n (repeat_extension l w x header items n) -∗
    repeat_support l c items n (repeat_extension_at roots l w x header items n).
  Proof.
    iIntros "Hsupport". rewrite /repeat_support. repeat case_decide; try done.
    iIntros (pool) "Hnew Hp Hstate Hentry Hpool".
    iApply ("Hsupport" with "Hnew Hp [Hstate] Hentry Hpool"). by iExists roots.
  Qed.

  Lemma wp_repeat_locked_at roots l c size iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    repeat_checks l size -∗ repeat_retain l -∗
    repeat_support l c items n (repeat_extension_at roots l w x header items n) -∗
    receiver (ptr x) x -∗ runtime_at roots w None -∗
    WP call_index (rl_locked l) (ptr x) iv {{ repeat_status l (ptr x) (output (ptr x) x (combine_sequence ops InPlace x (RepeatBy n) w)) }}.
  Proof.
    iIntros (Hi Hrow Hclass) "Hchecks Hnew Hsupport Hp Hw".
    iDestruct "Hw" as (pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iAssert (⌜consistent w⌝)%I as %Hconsistent.
    { by iDestruct "Hseq" as "(%Hconsistent & _)". }
    have Hitems := public_contents effects _ _ _ _ _ Hrow.
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (h Hrow')
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hrow'. injection Hrow' as <-.
    iDestruct "Hentry" as (base cap flags Hflag)
      "(Htype & Hflags & (Hlen & Hheader) & Hslots)".
    iApply (wp_repeat_locked _ _ _ _ _ _ _ Hi with "Hchecks Hlen").
    iIntros "Hlen".
    iAssert (stored_list token ptr x header items) with "[Htype Hflags Hlen Hheader Hslots]"
      as "Hentry". { iExists base, cap, flags. by iFrame. }
    iAssert (open_at roots w x header items) with "[Hseq Hcounts Hupper Hpub Hrest]"
      as "Hstate". { by iFrame. }
    rewrite /repeat_support /repeat_service.
    destruct (decide (Z.of_nat (length items) = 0 ∨ n = 1)) as [Hid|Hchange].
    - iApply (wp_repeat_return with "Hnew Hp").
      { apply (repeat_same _ _ _ _ _ _ _ _ _ Hconsistent Hrow Hclass).
        destruct Hid; [left; apply length_zero_iff_nil; lia|by right]. }
      iApply (restore_deletion with "[Hstate] Hentry Hpool"). by iExists roots.
    - rewrite /repeat_change. destruct (decide (n < 1)).
      + iDestruct "Hsupport" as "[%Hsame Hsupport]".
        iApply (wp_repeat_clear token γ η ptr outside resident reserve effects
          empty other l c w x header items n pool
          Hsame Hrow Hclass ltac:(lia) with "Hsupport Hnew Hp [Hstate] Hentry Hpool").
        by iExists roots.
      + rewrite /repeat_larger. destruct (decide (Z.of_nat (length items) * n > max_int i64)).
        * iSpecialize ("Hsupport" $! w pool with "Hpool").
          iApply (wp_wand with "Hsupport"). iIntros (v) "Hfailure".
          iDestruct "Hfailure" as (next err Herr) "Hpool".
          iFrame "Hp". iExists (Raised err), w. iSplit.
          { iPureIntro. apply (repeat_resize_error _ _ _ _ w x header items n err
              Hrow Hclass); [intros ->; simpl in Hchange; lia|lia|done]. }
          iSplit; first by iPureIntro; apply val_to_of_loc.
          iApply (restore_deletion with "[Hstate] Hentry Hpool"). by iExists roots.
        * by iApply ("Hsupport" with "Hnew Hp Hstate Hentry Hpool").
  Qed.

  Lemma wp_list_repeat_body_at roots l c slot size iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry slot (list_repeat_slot l) -∗ repeat_checks l size -∗ repeat_retain l -∗
    repeat_support l c items n (repeat_extension_at roots l w x header items n) -∗
    receiver (ptr x) x -∗ runtime_at roots w None -∗
    WP call_index slot (ptr x) iv {{ repeat_result (output (ptr x) x (combine_sequence ops InPlace x (RepeatBy n) w)) }}.
  Proof.
    iIntros (Hi Hrow Hclass) "Hslot Hchecks Hnew Hsupport Hp Hw".
    iApply (wp_list_inplace_repeat _ _ _ _ _ _ Hi with "Hslot").
    by iApply (wp_repeat_locked_at roots l c size iv n w x header items Hi Hrow Hclass
      with "Hchecks Hnew Hsupport Hp Hw").
  Qed.

  Lemma wp_list_repeat_body l c slot size iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry slot (list_repeat_slot l) -∗ repeat_checks l size -∗ repeat_retain l -∗
    repeat_support l c items n (repeat_extension l w x header items n) -∗
    receiver (ptr x) x -∗ runtime w None -∗
    WP call_index slot (ptr x) iv {{ repeat_result (output (ptr x) x (combine_sequence ops InPlace x (RepeatBy n) w)) }}.
  Proof.
    iIntros (Hi Hrow Hclass) "Hslot Hchecks Hnew Hsupport Hp Hw".
    iDestruct "Hw" as (roots) "Hw".
    iApply (wp_list_repeat_body_at roots l c slot size iv n w x header items
      Hi Hrow Hclass with "Hslot Hchecks Hnew [Hsupport] Hp Hw").
    by iApply (repeat_support_at with "Hsupport").
  Qed.

  (* Returning the table fields separately also permits an enclosing
     dispatcher to install them in the next call. *)
  Theorem wp_repeat_dispatch_at roots e api l c size table fn p iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗
    repeat_support l c items n (repeat_extension_at roots l w x header items n) -∗
    receiver p x -∗ runtime_at roots w None -∗
    WP call_index api p iv {{ v, list_repeat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (RepeatBy n) w) v }}.
  Proof.
    iIntros (Hi Hrow Hcls) "Hapi Hget Hpath Hslot Hchecks Hnew Hsupport Hp Hw".
    iAssert (⌜p = ptr x⌝)%I as %->.
    { iDestruct "Hw" as (pool Hresident) "[Hseq _]".
      by iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[? _]. }
    iApply (wp_exact_repeat_path_at token γ η ptr outside resident reserve effects roots
      e api (ptr x) iv n x header items w table fn _ Hi Hrow Hcls
      with "Hapi Hget Hpath Hp Hw").
    iIntros "Hpath Hp Hw".
    iPoseProof (wp_list_repeat_body_at roots l c (fn_loc fn) size iv n w x header items Hi Hrow Hcls
      with "Hslot Hchecks Hnew Hsupport Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hout]". by iFrame.
  Qed.

  Theorem wp_repeat_dispatch e api l c size table fn p iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗
    repeat_support l c items n (repeat_extension l w x header items n) -∗
    receiver p x -∗ runtime w None -∗
    WP call_index api p iv {{ v, list_repeat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (RepeatBy n) w) v }}.
  Proof.
    iIntros (Hi Hrow Hcls) "Hapi Hget Hpath Hslot Hchecks Hnew Hsupport Hp Hw".
    iDestruct "Hw" as (roots) "Hw".
    iApply (wp_repeat_dispatch_at roots e api l c size table fn p iv n w x header items
      Hi Hrow Hcls with "Hapi Hget Hpath Hslot Hchecks Hnew [Hsupport] Hp Hw").
    by iApply (repeat_support_at with "Hsupport").
  Qed.

  Definition repeat_without_resize (items : list Id) n : Prop :=
    items = [] ∨ n ≤ 1 ∨ Z.of_nat (length items) * n > max_int i64.

  (* This direct call goes all the way from PySequence_InPlaceRepeat
     to the new result reference or the pending MemoryError. It never
     assumes a list-resize or bulk-increment contract. *)
  Theorem wp_PySequence_InPlaceRepeat_early e api l c size table fn p iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    repeat_without_resize items n ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗ repeat_support l c items n emp%I -∗
    receiver p x -∗ runtime w None -∗
    WP call_index api p iv {{ v, list_repeat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (RepeatBy n) w) v }}.
  Proof.
    iIntros (Hi Hrow Hcls Hlimit) "Hapi Hget Hpath Hslot Hchecks Hnew Hsupport Hp Hw".
    iApply (wp_repeat_dispatch e api l c size table fn p iv n w x header items
      Hi Hrow Hcls with "Hapi Hget Hpath Hslot Hchecks Hnew [Hsupport] Hp Hw").
    rewrite /repeat_support. repeat case_decide; try done.
    destruct Hlimit as [-> | ?]; [simpl in *|]; lia.
  Qed.
End Repetition.
