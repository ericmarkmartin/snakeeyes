From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListSetRelease
  ListRepeatSlot ListRepeatReturn ListRepeatFrame ListRoots ListRepeatApi ListRepeatRuntime
  Fields SizeDispatch TruthDispatch CountedIdentity
  SequenceProbe ListConcatCode ConcatProbe ListConcatSlot ListExtend ListConcatRoute
  ListConcatModel.

Local Open Scope Z_scope.

Section Self.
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
  Local Notation input := (repeat_input token γ η ptr outside resident reserve).
  Local Notation support := (repeat_services token γ η ptr outside resident reserve effects).

  Lemma concat_pointer roots p x w :
    receiver p x -∗ runtime_at roots w None -∗ ⌜p = ptr x ∧ live (sequence_heap w) x⌝.
  Proof.
    iIntros "Hp Hw". iDestruct "Hw" as (pool Hresident) "[Hseq _]".
    by iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %?.
  Qed.

  Lemma wp_concat_self_slot env r l c check copy ext extend slot size w x header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry slot (list_concat_slot l extend) -∗ fntbl_entry extend (extend_body ext l) -∗
    repeat_checks l size -∗ repeat_retain l -∗ support env r l c check copy items 2 -∗
    receiver (ptr x) x -∗ input w items 2 -∗
    WP call_pair slot (ptr x) (ptr x)
      {{ pointer_result (output (ptr x) x (combine_sequence ops InPlace x (ConcatWith x) w)) }}.
  Proof.
    iIntros (Hrow Hcls) "Hslot Hextend Hchecks Hnew Hservice Hp Hinput".
    iDestruct "Hinput" as (roots Hbudget) "Hw".
    iDestruct (concat_pointer with "Hp Hw") as %[_ Hlive].
    iPoseProof (list_live_pointer token γ η ptr outside resident reserve roots w x None Hlive)
      as "#Hvalid".
    set action := combine_sequence ops InPlace x (RepeatBy 2) w.
    iApply (wp_wand with "[Hslot Hextend Hchecks Hnew Hservice Hp Hw]").
    { iApply (wp_list_inplace_concat l extend slot (ptr x) (ptr x) (output (ptr x) x action)
        with "Hslot").
      iApply (wp_extend_self with "Hextend Hvalid Hw"). iIntros "Hw".
      iApply repeat_to_status.
      iApply (wp_repeat_locked_at token γ η ptr outside resident reserve effects empty other
        roots l c size (i2v 2 i64) 2 w x header items eq_refl Hrow Hcls
        with "Hchecks Hnew [Hservice] Hp Hw").
      by iApply (repeat_services_at token γ η ptr outside resident reserve effects empty other
        roots env r l c check copy w x header items 2 Hrow Hcls Hbudget with "Hservice"). }
    iIntros (v) "[$ [$ Hresult]]". iDestruct "Hresult" as (out after Hstep) "Hresult".
    iExists out, after. iFrame. iPureIntro.
    by apply (proj1 (self_concat effects (max_int i64) empty other w x header items out after
      Hrow Hcls)).
  Qed.

  (* One handle suffices even though the C call uses it twice. Framing a
     second handle recovers the usual binary API postcondition. *)
  Theorem wp_PySequence_InPlaceConcat_self env r l c check copy ext extend
      e api size table fn p w x header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗
    fntbl_entry extend (extend_body ext l) -∗ repeat_checks l size -∗ repeat_retain l -∗
    support env r l c check copy items 2 -∗ receiver p x -∗ input w items 2 -∗
    WP call_pair api p p {{ v, list_concat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (ConcatWith x) w) v }}.
  Proof.
    iIntros (Hrow Hcls) "Hapi Hget Hpath Hslot Hextend Hchecks Hnew Hservice Hp Hinput".
    iDestruct "Hinput" as (roots Hbudget) "Hw".
    iDestruct (concat_pointer with "Hp Hw") as %[-> Hlive].
    iPoseProof (list_live_pointer token γ η ptr outside resident reserve roots w x None Hlive)
      as "#Hvalid".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hb". { iDestruct ("Hvalid" with "Hw") as "[$ _]". }
    iApply (wp_exact_concat_path_at token γ η ptr outside resident reserve effects roots e
      api (ptr x) (ptr x) x header items w table fn _ Hrow Hcls
      with "Hapi Hget Hb Hpath Hp Hw").
    iIntros "Hpath Hp Hw".
    iPoseProof (wp_concat_self_slot env r l c check copy ext extend (fn_loc fn) size w x
      header items Hrow Hcls with "Hslot Hextend Hchecks Hnew Hservice Hp [Hw]") as "Hcall".
    { iExists roots. by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hout]". by iFrame.
  Qed.
End Self.
