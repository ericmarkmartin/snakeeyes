From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction Objects
  SequenceStorage BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership SequenceStorage
  GraphHandles GraphRoots Realization BuilderState BuilderNew PackState.

Section Builder.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Local Notation fx := (builder_effects policy).
  Local Notation family := TuplePayload.
  Local Notation header := (fresh_header fx family).
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation hold := (root γ).
  Local Notation result := (api_result Id Id).
  Local Notation fault := (build_fault policy AllocationFailed).
  Local Notation create := (builder_new policy γ η ρ family).
  Implicit Types (items : list Id) (w : sequence_world Id).

  Definition finish_world items x w :=
    put_payload (put_payload w x header (PrivateSlots family (Some <$> items)))
      x header (Published family items).

  (* A private row and the authoritative store must agree. The old
     slots contain no objects, so this batch update cannot run a
     finalizer halfway through publication. *)
  Definition finish items (v : option Id) (Φ : result -> iProp Σ) :=
    match v with
    | None => Φ (Raised fault)
    | Some x => (∃ w rs, ⌜items_live w items⌝ ∗ sequence_store γ η w rs ∗
        builder γ η x header family (vacant (Z.of_nat (length items))) ∗
        (sequence_store γ η (finish_world items x w) rs -∗ hold x -∗ Φ (Returned x)))%I
    end.

  Definition build : binding Σ (list Id) result.
  Proof.
    refine {| run := λ items Φ, match items with
      | [] => run (graph_pin γ) (Some empty) (λ _, Φ (Returned empty))
      | _ :: _ => run create (Z.of_nat (length items)) (λ v, finish items v Φ)
      end |}.
    iIntros ([|x xs] Φ Ψ) "H Hk".
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros ([y|]) "H"; last by iApply "Hk".
      iDestruct "H" as (w rs Hlive) "(Hs & Hb & H)".
      iExists w,rs. iFrame. iSplit; first done.
      iIntros "Hs Hy". iApply "Hk". by iApply ("H" with "Hs Hy").
  Defined.

  Lemma realize_build : realizable build.
  Proof.
    iIntros (items Φ) "H". rewrite /build /=. destruct items as [|a items].
    - iMod (realize_pin γ (Some empty) (λ _, Φ (Returned empty)) with "H") as (_) "H". by iExists (Returned empty).
    - iMod (realize_new policy γ η ρ family (Z.of_nat (length (a :: items))) (λ v, finish (a::items) v Φ) with "H") as ([x|]) "H";
        last by iExists (Raised fault).
      iDestruct "H" as (w rs Hlive) "(Hs & Hb & H)".
      iMod (fill_batch fx γ η _ _ _ _ family _ Hlive with "Hs Hb") as "(Hs & Hb & _)".
      iMod (publish_builder fx γ η _ _ _ _ family _ with "Hs Hb") as "(Hs & _ & Hx & _)".
      iModIntro. iExists (Returned x). by iApply ("H" with "Hs Hx").
  Qed.

  Lemma run_empty w Φ :
    state w None -∗ (state w None -∗ hold empty -∗ Φ (Returned empty)) -∗
    run build [] Φ.
  Proof.
    iIntros "[Hw [Hx Hrow]] Hk".
    iDestruct "Hw" as (rs) "((%Hc & Hs & Hmap) & Hr)".
    iDestruct (root_live with "Hs Hx") as %Hlive.
    iApply (run_pin γ _ _ _ _ Hlive with "Hs"). iIntros "Hs Hnew".
    iApply ("Hk" with "[-Hnew] Hnew"). iFrame "Hx Hrow". iExists _. by iFrame.
  Qed.

  Local Lemma run_more x xs Φ :
    run build (x :: xs) Φ ⊣⊢
      run create (Z.of_nat (length (x :: xs))) (λ v, finish (x :: xs) v Φ).
  Proof. done. Qed.

  Lemma run_build items w :
    items_live w items -> state w None -∗
    run_effect state build items (packing policy empty items) w
      (λ out _, success_refs hold out).
  Proof.
    iIntros (Hlive) "Hw". destruct items as [|x xs].
    - iApply (run_empty with "Hw"). iIntros "Hw Hx". iExists w. by iFrame.
    - iDestruct "Hw" as "[Hw Hcache]".
      have Hsize := packed_size policy (x :: xs).
      rewrite /run_effect run_more.
      destruct (over_budget policy (x :: xs)) eqn:Hbudget.
      + iApply (run_new_failed policy γ η ρ family _ _ _ Hsize).
        iPoseProof (run_build_failure policy γ η ρ w AllocationFailed with "Hw") as "H".
        iApply (run_wand with "H").
        iIntros (_) "Hw". iExists w. iFrame. iPureIntro.
        by rewrite /packing /predict Hbudget.
      + iPoseProof (run_new_slots policy γ η ρ family w _ Hsize with "Hw") as "H".
        iApply (run_wand with "H"). iIntros (v) "(-> & [_ Hb] & Hw)".
        iDestruct "Hb" as (h) "Hb". iDestruct "Hw" as (rs) "[Hs Hr]".
        iDestruct "Hb" as "[Hx Hd]".
        iDestruct (payload_lookup with "Hs Hd") as %Hrow.
        rewrite /new_slots /put_payload /= lookup_insert_eq in Hrow. injection Hrow as Hh. subst h.
        iExists (slots policy (x :: xs) w),rs.
        iFrame "Hs Hx Hd". iSplit; first by iPureIntro; apply retained.
        iIntros "Hs Hx". iExists (assembled policy (x :: xs) w). iSplit.
        { iPureIntro. by rewrite /packing /predict Hbudget. }
        iFrame "Hcache Hx". iExists _. by iFrame.
  Qed.
End Builder.
