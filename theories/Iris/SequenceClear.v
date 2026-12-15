From Stdlib Require Import ZArith List Lia.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Sequence SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage SequenceProducts.
Require SnakeEyes.Iris.ReleaseAll.

Section Release.
  Context `{Countable Id, !objectsG Σ Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable γ : object_names.
  Variable state : sequence_world Id -> gmultiset Id -> iProp Σ.
  Variable drop : binding Σ Id unit.
  Implicit Types (items : list Id) (rs : gmultiset Id).

  (* Each displaced edge becomes a separate root until its own drop.
     This includes repeated occurrences of the same identity. *)
  Fixpoint detached_roots rs items :=
    match items with
    | [] => rs
    | y :: rest => detached_roots rs rest ⊎ {[+ y +]}
    end.

  Definition detached_refs items : iProp Σ := ([∗ list] y ∈ items, root γ y)%I.

  Definition run_drops := ReleaseAll.run_drops drop.
  Definition drain_binding := ReleaseAll.drain_binding drop.

  Definition drop_detached_spec : iProp Σ :=
    (□ ∀ y w rs, root γ y -∗ state w (rs ⊎ {[+ y +]}) -∗
      run drop y (λ _, ∃ after, ⌜on_item_release effects y w after⌝ ∗ state after rs))%I.

  Lemma release_detached w rs items :
    drop_detached_spec -∗ detached_refs items -∗ state w (detached_roots rs items) -∗
    run drain_binding items (λ _, ∃ after, ⌜drain_items effects items w after⌝ ∗ state after rs)%I.
  Proof.
    revert w. induction items as [|y rest IH]; iIntros (w) "#Hdrop Hrefs Hw".
    - iExists w. iFrame. iPureIntro. constructor.
    - iDestruct "Hrefs" as "[Hy Hrefs]".
      iPoseProof ("Hdrop" $! y w (detached_roots rs rest) with "Hy Hw") as "H".
      iApply (run_wand drop with "H"). iIntros (u) "H".
      iDestruct "H" as (mid Hrelease) "Hw".
      iPoseProof (IH mid with "Hdrop Hrefs Hw") as "Hnext".
      iApply (run_wand drain_binding with "Hnext").
      iIntros (u') "H". iDestruct "H" as (after Hrest) "Hw".
      iExists after. iFrame. iPureIntro. by eapply Dropped; eassumption.
  Qed.
End Release.

Section Clear.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)} {E : Type}.
  Variable effects : sequence_effects Id E.
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (rs : gmultiset Id) (x y a b : Id) (header : sequence_header Id) (items : list Id).

  Lemma pin_items γ η w rs items :
    items_live w items -> sequence_store γ η w rs ==∗
    sequence_store γ η w (detached_roots rs items) ∗ detached_refs γ items.
  Proof.
    induction items as [|y rest IH]; iIntros (Hlive) "Hs".
    - rewrite /detached_refs big_sepL_nil. by iFrame.
    - iMod (IH with "Hs") as "[Hs Hrest]".
      { intros v Hv. apply Hlive. by right. }
      iMod (root_from_sequence _ _ _ _ y with "Hs") as "[Hs Hy]".
      { apply Hlive. by left. }
      rewrite /detached_refs big_sepL_cons. by iFrame.
  Qed.

  Lemma detach_list γ η w rs x header items :
    let mid := put_payload w x header (Published ListPayload []) in
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η mid (detached_roots rs (rev items)) ∗
    published γ η x 1 header ListPayload [] ∗ detached_refs γ (rev items) ∗
    ⌜stored mid ListPayload x []⌝.
  Proof.
    iIntros (mid) "Hs Hx".
    iDestruct (published_live with "Hs Hx") as %Hlive.
    iMod (pin_items _ _ _ _ _ (reverse_live _ _ Hlive) with "Hs") as "[Hs Hrefs]".
    iMod (SequenceStorage.update_payload _ _ _ _ _ _ _ _ (ModifyList items [])
      with "Hs Hx") as "[Hs Hx]".
    { intros y. by rewrite /= elem_of_nil. }
    iModIntro. iFrame. iPureIntro. exists header. by rewrite /= lookup_insert_eq.
  Qed.

  Definition list_state γ η x w rs : iProp Σ :=
    (sequence_store γ η w rs ∗
      ∃ h current, published γ η x 1 h ListPayload current)%I.

  (* A drop is free to run a finalizer and change the list. Recover
     its actual contents, then issue the independent result root. *)
  Lemma clear_and_release γ η w rs x header items n drop :
    (n <= 0)%Z ->
    drop_detached_spec effects γ (list_state γ η x) drop -∗
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    run (drain_binding drop) (rev items) (λ _,
      |==> ∃ after h current, ⌜inplace_product effects x (RepeatBy n) w after⌝ ∗
        sequence_store γ η after (rs ⊎ {[+ x +]}) ∗
        published γ η x 1 h ListPayload current ∗ root γ x)%I.
  Proof.
    iIntros (Hn) "#Hdrop Hs Hx". iDestruct (payload_lookup with "Hs Hx") as %Hx.
    iMod (detach_list with "Hs Hx") as "(Hs & Hx & Hrefs & _)".
    set mid := put_payload w x header (Published ListPayload []).
    iModIntro.
    iPoseProof (release_detached effects γ (list_state γ η x) drop mid rs (rev items)
      with "Hdrop Hrefs [Hs Hx]") as "Hrun".
    { iFrame "Hs". iExists header, []. done. }
    iApply (run_wand with "Hrun").
    iIntros (u) "H". iDestruct "H" as (after Hdrain) "[Hs Hcurrent]".
    iDestruct "Hcurrent" as (h current) "Hx".
    iDestruct (payload_lookup with "Hs Hx") as %Hrow.
    iMod (root_published _ _ _ _ ListPayload x current with "Hs") as "[Hs Hr]".
    { by exists h. }
    iModIntro. iExists after, h, current. iFrame. iPureIntro.
    by apply (inplace_clear effects _ _ _ _ _ _ Hn Hx).
  Qed.

  Lemma finish_detached γ η w rs y :
    sequence_store γ η w (rs ⊎ {[+ y +]}) -∗ root γ y ==∗ sequence_store γ η w rs.
  Proof.
    iIntros "Hs Hy". iMod (release_sequence_root with "Hs Hy") as "Hs".
    have Hrs : (rs ⊎ {[+ y +]}) ∖ {[+ y +]} = rs.
    { apply gmultiset_eq. intros z. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    by rewrite Hrs.
  Qed.

  (* The first released item b appends y. Item a then observes that
     new list, and the caller receives it as the result of x *= 0. *)
  Example clear_repopulates γ η w rs x header a b y :
    let empty := put_payload w x header (Published ListPayload []) in
    let after := put_payload empty x header (Published ListPayload [y]) in
    on_item_release effects b empty after ->
    on_item_release effects a after after ->
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload [a;b] -∗
    root γ y ==∗
    sequence_store γ η after (rs ⊎ {[+ x +]}) ∗
    published γ η x 1 header ListPayload [y] ∗ root γ x ∗ root γ y ∗
    ⌜stored empty ListPayload x [] /\ stored after ListPayload x [y] /\
      inplace_product effects x (RepeatBy 0) w after⌝.
  Proof.
    iIntros (empty after Hb Ha) "Hs Hx Hy".
    iDestruct (payload_lookup with "Hs Hx") as %Hbefore.
    iMod (detach_list with "Hs Hx") as "(Hs & Hx & Hrefs & %Hempty)".
    iEval (rewrite /detached_refs /=) in "Hrefs".
    iDestruct "Hrefs" as "(Hb & Ha & _)".
    iMod (append_list effects _ _ _ _ _ _ _ _ with "Hs Hx Hy") as "(Hs & Hx & Hy & _)".
    iMod (finish_detached _ _ _ (rs ⊎ {[+ a +]}) b with "Hs Hb") as "Hs".
    iMod (finish_detached with "Hs Ha") as "Hs".
    have Hafter : stored after ListPayload x [y] by exists header; rewrite /= lookup_insert_eq.
    iMod (root_published _ _ _ _ _ _ _ Hafter with "Hs") as "[Hs Hr]".
    iModIntro. iFrame. iPureIntro. split; first done. split; first done.
    apply (inplace_clear effects _ _ _ _ _ _ (Z.le_refl _) Hbefore).
    eapply Dropped; first exact Hb. eapply Dropped; [exact Ha|constructor].
  Qed.
End Clear.
