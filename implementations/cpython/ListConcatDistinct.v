From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListSetRelease
  ListRepeatSlot ListRepeatReturn ListRoots
  Fields SizeDispatch TruthDispatch CountedIdentity
  SequenceProbe ListConcatCode ConcatProbe ListConcatSlot ListExtend ListConcatRoute
  ListConcatModel ListExtendRows ListExtendAccess ListExtendTemporary ListExtendPath.

Local Open Scope Z_scope.

Section Distinct.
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
  Local Notation guard := (extension_guard γ outside resident).
  Local Notation code := (extend_entries token reserve effects).
  Implicit Types (w : sequence_world Id) (x y : Id) (hx hy : sequence_header Id)
    (xs ys : list Id).

  Lemma wp_concat_distinct_slot path ext l extend slot w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published ListPayload ys) ->
    sequence_class hx = family_class effects ListPayload ->
    sequence_class hy = family_class effects ListPayload ->
    ptr (family_class effects ListPayload) = ex_list ext ->
    fntbl_entry slot (list_concat_slot l extend) -∗ code path ext l extend true -∗
    repeat_retain l -∗ receiver (ptr x) x -∗ guard y -∗ runtime w None -∗
    WP call_pair slot (ptr x) (ptr y)
      {{ pointer_result (λ v, guard y ∗ output (ptr x) x
        (combine_sequence ops InPlace x (ConcatWith y) w) v)%I }}.
  Proof.
    iIntros (Hne Hx Hy Hcx Hcy Hlist) "Hslot Hextend Hnew Hp Hguard Hw".
    iApply (wp_list_inplace_concat with "Hslot").
    iPoseProof (wp_extend_exact_rows token γ η ptr outside resident reserve effects
      path ext l extend true w x y hx hy xs ys Hne Hx Hy ltac:(by rewrite Hcx)
      ltac:(by rewrite Hcy) with "Hextend Hguard [] Hw") as "Hrun"; first done.
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hguard & _ & Hout)".
    have Hmodel := concat_outcome effects (max_int i64) empty other w x y hx hy xs ys.
    iDestruct "Hout" as "[(%Hbad & Herr)|(%Hgood & Hw)]".
    - destruct Hbad as [-> Hne']. iDestruct "Herr" as (err Herr) "Hw".
      iLeft. iSplit; first done. iFrame "Hguard Hp". iExists (Raised err), w. iSplit.
      { by iPureIntro; apply (proj2 (Hmodel _ _ Hx Hy Hcx Hcy)). }
      iSplit; first by iPureIntro; apply val_to_of_loc. done.
    - destruct Hgood as [-> Hfit]. iRight. iSplit; first done.
      set after := put_payload w x hx (Published ListPayload (xs ++ ys)).
      have Haction : combine_sequence ops InPlace x (ConcatWith y) w (Returned x) after.
      { apply (proj2 (Hmodel _ _ Hx Hy Hcx Hcy)). simpl. auto. }
      iPoseProof (wp_repeat_return token γ η ptr outside resident reserve l x after _
        Haction with "Hnew Hp Hw") as "Hret".
      iApply (wp_wand with "Hret"). iIntros (v) "[$ $]". done.
  Qed.

  Theorem wp_PySequence_InPlaceConcat_distinct_guarded path ext l extend
      e api table fn p w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published ListPayload ys) ->
    sequence_class hx = family_class effects ListPayload ->
    sequence_class hy = family_class effects ListPayload ->
    ptr (family_class effects ListPayload) = ex_list ext ->
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗ code path ext l extend true -∗
    repeat_retain l -∗ receiver p x -∗ guard y -∗ runtime w None -∗
    WP call_pair api p (ptr y) {{ v, list_concat_path ptr effects table fn ∗ guard y ∗
      output p x (combine_sequence ops InPlace x (ConcatWith y) w) v }}.
  Proof.
    iIntros (Hne Hx Hy Hcx Hcy Hlist)
      "Hapi Hget Hpath Hslot Hcode Hnew Hp Hguard Hw".
    iDestruct "Hp" as "[-> Hp]".
    iDestruct "Hw" as (roots) "Hw".
    iAssert (loc_in_bounds (ptr y) 0) as "#Hb".
    { iDestruct "Hw" as (pool _) "(Hseq & Hcounts & _)".
      iDestruct (sequence_addresses _ _ _ _ _ _ _ Hy with "Hseq") as %[Hlive _].
      by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
    iApply (wp_exact_concat_path_at token γ η ptr outside resident reserve effects roots e
      api (ptr x) (ptr y) x hx xs w table fn _ Hx Hcx with "Hapi Hget Hb Hpath [$Hp] Hw"); first done.
    iIntros "Hpath Hp Hw".
    iPoseProof (wp_concat_distinct_slot path ext l extend (fn_loc fn) w x y hx hy xs ys
      Hne Hx Hy Hcx Hcy Hlist with "Hslot Hcode Hnew Hp Hguard [Hw]") as "Hcall".
    { by iExists roots. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hout]". by iFrame.
  Qed.

  (* The usual concat_spec postcondition, together with the borrowed
     dispatch table. For a known caller-owned root, the guarded theorem
     above also applies without the resident-count premise. *)
  Theorem wp_PySequence_InPlaceConcat_distinct path ext l extend
      e api table fn p q w x y hx hy xs ys :
    x ≠ y -> payloads w !! x = Some (hx, Published ListPayload xs) ->
    payloads w !! y = Some (hy, Published ListPayload ys) ->
    sequence_class hx = family_class effects ListPayload ->
    sequence_class hy = family_class effects ListPayload ->
    ptr (family_class effects ListPayload) = ex_list ext ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    list_concat_path ptr effects table fn -∗
    fntbl_entry (fn_loc fn) (list_concat_slot l extend) -∗ code path ext l extend true -∗
    repeat_retain l -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair api p q {{ v, list_concat_path ptr effects table fn ∗ receiver q y ∗
      output p x (combine_sequence ops InPlace x (ConcatWith y) w) v }}.
  Proof.
    iIntros (Hne Hx Hy Hcx Hcy Hlist Houtside)
      "Hapi Hget Hpath Hslot Hcode Hnew Hp Hq Hw".
    iDestruct "Hq" as "[-> Hq]".
    iPoseProof (guard_argument γ ptr outside resident y Houtside with "[$Hq]") as "Hguard"; first done.
    iPoseProof (wp_PySequence_InPlaceConcat_distinct_guarded path ext l extend e api table fn
      p w x y hx hy xs ys Hne Hx Hy Hcx Hcy Hlist
      with "Hapi Hget Hpath Hslot Hcode Hnew Hp Hguard Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ [Hguard $]]".
    by iApply (guard_handle with "Hguard").
  Qed.
End Distinct.
