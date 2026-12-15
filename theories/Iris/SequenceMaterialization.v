From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Operators Sequence SequenceStorage
  SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage SequenceProducts SequenceClear.

Section Materialization.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable limit : Z.
  Variable empty_tuple : Id.
  Variable other : sequence_ops (sequence_world Id) Id E.
  Local Notation ops := (product_ops effects limit empty_tuple other).
  Local Notation placement w k how x arg :=
    (place_product empty_tuple k (direct_product k how) x arg w).
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (rs : gmultiset Id) (x y : Id) (k : array_kind) (arg : operand Id).

  Definition product_input γ η x (place : product_placement Id) : iProp Σ :=
    match place with
    | UpdateList => (∃ h items, published γ η x 1 h ListPayload items)%I
    | _ => emp%I
    end.

  Definition product_output γ η k y (place : product_placement Id) : iProp Σ :=
    match place with
    | AllocateProduct => (∃ items, published γ η y 1 (fresh_header effects k) k items)%I
    | UpdateList => (∃ h items, published γ η y 1 h ListPayload items)%I
    | ReturnTuple _ => emp%I
    end.

  (* The dispatch relation supplies the placement and resulting world.
     Only an in-place list change needs exclusive input shape ownership.
     ReturnTuple leaves existing fractional tuple borrows untouched. *)
  Lemma materialize_return γ η w rs k how x arg y after :
    product_family effects w x arg = Some k ->
    (match k, how, arg with ListPayload, InPlace, RepeatBy n => (0 < n)%Z | _, _, _ => True end) ->
    combine_sequence ops how x arg w (Returned y) after ->
    sequence_store γ η w rs -∗ product_input γ η x (placement w k how x arg) ==∗
    sequence_store γ η after (rs ⊎ {[+ y +]}) ∗ root γ y ∗
    product_output γ η k y (placement w k how x arg).
  Proof.
    iIntros (Hfamily Hstable Hcall) "Hs Hinput".
    apply (dispatch_product effects limit empty_tuple other _ _ _ _ _ _ _ Hfamily) in Hcall.
    destruct Hcall as (values & _ & _ & Hresult).
    have Hkind := placement_kind empty_tuple k how x arg w.
    destruct (placement w k how x arg) as [|alias|].
    - destruct Hresult as (items & Hitems & Hfresh & Hclass & ->).
      iMod (copy_combined effects γ η w rs k x arg items y Hitems Hfresh Hclass
        with "Hs") as "(Hs & Hy & Hr & _)".
      iModIntro. by iFrame.
    - destruct Hresult as (-> & -> & Hstored).
      iMod (root_published _ _ _ _ _ _ _ Hstored with "Hs") as "[$ $]". done.
    - destruct Hkind as [-> ->].
      destruct Hresult as (-> & h & old & new & Hrow & Hnew & Hafter).
      iDestruct "Hinput" as (h' previous) "Hx".
      iDestruct (payload_lookup with "Hs Hx") as %Hbefore.
      rewrite Hrow in Hbefore. injection Hbefore as <- <-.
      have Hcommit : after = put_payload w x h (Published ListPayload new).
      { destruct arg; first done. by rewrite (proj2 (Z.leb_gt _ _) Hstable) in Hafter. }
      subst after.
      iMod (grow_list effects _ _ _ _ _ _ _ _ _ Hstable Hnew with "Hs Hx") as "(Hs & Hx & Hr & _)".
      iModIntro. by iFrame.
  Qed.

  (* The clearing case commits before executing any release callback.
     The postcondition recovers the graph after the last one. *)
  Lemma materialize_clear γ η w rs x h items n drop :
    (n <= 0)%Z -> sequence_class h = family_class effects ListPayload ->
    drop_detached_spec effects γ (list_state γ η x) drop -∗
    sequence_store γ η w rs -∗ published γ η x 1 h ListPayload items ==∗
    run (drain_binding drop) (rev items) (λ _,
      |==> ∃ after, ⌜combine_sequence ops InPlace x (RepeatBy n) w (Returned x) after⌝ ∗
        sequence_store γ η after (rs ⊎ {[+ x +]}) ∗ root γ x ∗
        product_output γ η ListPayload x UpdateList)%I.
  Proof.
    iIntros (Hn Hclass) "Hdrop Hs Hx".
    iDestruct (payload_lookup with "Hs Hx") as %Hrow.
    iMod (clear_and_release effects _ _ _ _ _ _ _ _ _ Hn with "Hdrop Hs Hx") as "Hrun".
    iModIntro. iApply (run_wand with "Hrun"). iIntros (u) "Hafter".
    iMod "Hafter" as (after h' current Hchange) "(Hs & Hx & Hr)".
    iModIntro. iExists after. iFrame "Hs Hr". iSplit; last by iExists h', current.
    iPureIntro. apply (repeat_clear effects limit empty_tuple other _ _ _ _ _ _ _ Hn Hrow Hclass).
    split; first done. by apply (inplace_clear effects _ _ _ _ _ _ Hn Hrow).
  Qed.
End Materialization.
