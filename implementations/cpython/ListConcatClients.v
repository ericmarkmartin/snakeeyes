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
  ListConcatModel ListConcatSelf.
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

  Local Notation runtime_at := (list_runtime_at token γ η ptr outside resident reserve).
  Local Notation input := (repeat_input token γ η ptr outside resident reserve).
  Local Notation support := (repeat_services token γ η ptr outside resident reserve effects).

  Theorem wp_client_iconcat_self env r l c check copy ext extend
      e client api size table fn p w x header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry client (impl_client_iconcat api) -∗
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗
    fntbl_entry extend (extend_body ext l) -∗ repeat_checks l size -∗ repeat_retain l -∗
    support env r l c check copy items 2 -∗ receiver p x -∗ input w items 2 -∗
    WP call_pair client p p {{ v, list_concat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (ConcatWith x) w) v }}.
  Proof.
    iIntros (Hrow Hcls) "Hclient Hapi Hget Hpath Hslot Hextend Hchecks Hnew Hservice Hp Hinput".
    iApply (wp_forward_pair with "Hclient").
    by iApply (wp_PySequence_InPlaceConcat_self token γ η ptr outside resident reserve effects
      empty other env r l c check copy ext extend e api size table fn p w x header items Hrow Hcls
      with "Hapi Hget Hpath Hslot Hextend Hchecks Hnew Hservice Hp Hinput").
  Qed.

  Theorem wp_client_iconcat_self_rows env r l c check copy ext extend
      e client api size table fn p w x header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry client (impl_client_iconcat api) -∗
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗
    fntbl_entry extend (extend_body ext l) -∗ repeat_checks l size -∗ repeat_retain l -∗
    support env r l c check copy items 2 -∗ receiver p x -∗ input w items 2 -∗
    WP call_pair client p p {{ v, list_concat_path ptr effects table fn ∗
      receiver p x ∗
      ((optional_ref owned (Some x) v ∗
        runtime (put_payload w x header (Published ListPayload (items ++ items))) None) ∨
       (optional_ref owned None v ∗ ∃ err after,
         ⌜items ≠ [] ∧ on_build_error effects AllocationFailed w err after⌝ ∗
         runtime after (Some err))) }}.
  Proof.
    iIntros (Hrow Hcls) "Hclient Hapi Hget Hpath Hslot Hextend Hchecks Hnew Hservice Hp Hinput".
    iPoseProof (wp_client_iconcat_self env r l c check copy ext extend e client api size
      table fn p w x header items Hrow Hcls
      with "Hclient Hapi Hget Hpath Hslot Hextend Hchecks Hnew Hservice Hp Hinput") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ [$ Hresult]]".
    iDestruct "Hresult" as (out after Hstep) "Hdone".
    apply (proj1 (concat_outcome effects (max_int i64) empty other w x x header header
      items items out after Hrow Hrow Hcls Hcls)) in Hstep.
    destruct out as [y|err].
    - destruct Hstep as [-> [-> _]]. by iLeft.
    - iRight. iDestruct "Hdone" as "[$ Hw]". iExists err, after. by iFrame.
  Qed.
End Client.
