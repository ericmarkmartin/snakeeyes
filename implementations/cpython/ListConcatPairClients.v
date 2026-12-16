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
  ListConcatModel ListConcatSelf ListConcatClients ListConcatDistinct ListExtendPath.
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

  Local Notation input := (repeat_input token γ η ptr outside resident reserve).
  Local Notation support := (repeat_services token γ η ptr outside resident reserve effects).


  (* Concrete inputs follow the identity branch. Only self-concatenation
     uses the bulk-refcount helper and its arithmetic budget. *)
  Definition concat_inputs path env r l c check copy ext extend size w (x y : Id) xs :=
    if decide (x = y) then
      (fntbl_entry extend (extend_body ext l) ∗ repeat_checks l size ∗
        support env r l c check copy xs 2 ∗ input w xs 2)%I
    else
      (⌜ptr (family_class effects ListPayload) = ex_list ext ∧
          (resident y -> (0 < outside y)%nat)⌝ ∗
        extend_entries token reserve effects path ext l extend true ∗ runtime w None)%I.

  Theorem wp_client_iconcat_lists path env r l c check copy ext extend
      e client api size table fn p q w x y hx hy xs ys :
    payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published ListPayload ys) ->
    sequence_class hx = family_class effects ListPayload ->
    sequence_class hy = family_class effects ListPayload ->
    fntbl_entry client (impl_client_iconcat api) -∗
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗ repeat_retain l -∗
    receiver p x -∗ receiver q y -∗
    concat_inputs path env r l c check copy ext extend size w x y xs -∗
    WP call_pair client p q {{ v, list_concat_path ptr effects table fn ∗
      receiver q y ∗ output p x (combine_sequence ops InPlace x (ConcatWith y) w) v }}.
  Proof.
    iIntros (Hx Hy Hcx Hcy)
      "Hclient Hapi Hget Hpath Hslot Hnew Hp Hq Hinput".
    rewrite /concat_inputs. destruct (decide (x = y)) as [->|Hne].
    - iDestruct "Hinput" as "(Hextend & Hchecks & Hservice & Hstate)".
      iDestruct "Hp" as "[-> Hp]". iDestruct "Hq" as "[-> Hq]".
      iPoseProof (wp_client_iconcat_self token γ η ptr outside resident reserve effects
        empty other env r l c check copy ext extend e client api size table fn (ptr y) w y hx xs Hx Hcx
        with "Hclient Hapi Hget Hpath Hslot Hextend Hchecks Hnew Hservice [$Hp] Hstate") as "Hrun";
        first done.
      iApply (wp_wand with "Hrun"). iIntros (v) "[$ $]". by iFrame.
    - iDestruct "Hinput" as "(%Hlink & Hcode & Hw)". destruct Hlink as [Hlist Houtside].
      iApply (wp_forward_pair with "Hclient").
      by iApply (wp_PySequence_InPlaceConcat_distinct token γ η ptr outside resident reserve
        effects empty other path ext l extend e api table fn p q w x y hx hy xs ys
        Hne Hx Hy Hcx Hcy Hlist Houtside with "Hapi Hget Hpath Hslot Hcode Hnew Hp Hq Hw").
  Qed.

  Theorem wp_client_iconcat_lists_rows path env r l c check copy ext extend
      e client api size table fn p q w x y hx hy xs ys :
    payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published ListPayload ys) ->
    sequence_class hx = family_class effects ListPayload ->
    sequence_class hy = family_class effects ListPayload ->
    fntbl_entry client (impl_client_iconcat api) -∗
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗ repeat_retain l -∗
    receiver p x -∗ receiver q y -∗
    concat_inputs path env r l c check copy ext extend size w x y xs -∗
    WP call_pair client p q {{ v, list_concat_path ptr effects table fn ∗
      receiver q y ∗ receiver p x ∗
      ((optional_ref owned (Some x) v ∗
        runtime (put_payload w x hx (Published ListPayload (xs ++ ys))) None) ∨
       (optional_ref owned None v ∗ ∃ err after,
         ⌜ys ≠ [] ∧ on_build_error effects AllocationFailed w err after⌝ ∗
         runtime after (Some err))) }}.
  Proof.
    iIntros (Hx Hy Hcx Hcy)
      "Hclient Hapi Hget Hpath Hslot Hnew Hp Hq Hinput".
    iPoseProof (wp_client_iconcat_lists path env r l c check copy ext extend
      e client api size table fn p q w x y hx hy xs ys Hx Hy Hcx Hcy
      with "Hclient Hapi Hget Hpath Hslot Hnew Hp Hq Hinput") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & $ & Hresult)".
    iDestruct "Hresult" as (out after Hstep) "Hdone".
    apply (proj1 (concat_outcome effects (max_int i64) empty other w x y hx hy
      xs ys out after Hx Hy Hcx Hcy)) in Hstep.
    destruct out as [z|err].
    - destruct Hstep as [-> [-> _]]. by iLeft.
    - iRight. iDestruct "Hdone" as "[$ Hw]". iExists err, after. by iFrame.
  Qed.
End Client.
