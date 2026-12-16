From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.bi.lib Require Import fractional.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing Result.
From SnakeEyes.Iris Require Import Contract Ownership Collection SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Sequences ReturnObject
  SequenceImport SequenceSweep ProjectionRoots ProjectionSweep ProjectionPair.

(* One caller owns two argument roots. It keeps the first returned
   identity live through the second call, including a failing second
   projection. The two machine tokens belong to separate invocations. *)
Section Twice.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : gmultiset Id.
  Variable fault : Id.
  Implicit Types (x y : Id).

  Definition two_roots storage x y : iProp Σ :=
    (root γ x ∗ projection_ownership γ η (outside ⊎ {[+ x +]}) fault storage y)%I.

  Lemma swap_inputs storage x y :
    two_roots storage x y -∗ two_roots storage y x.
  Proof.
    have Heq : projection_roots (outside ⊎ {[+ x +]}) fault y =
      projection_roots (outside ⊎ {[+ y +]}) fault x by unfold projection_roots; multiset_solver.
    iIntros "[Hx (Hs & Hfault & Hy)]". iEval (rewrite Heq) in "Hs". by iFrame.
  Qed.

  Variable limit : Z.
  Variable x y : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable i j : Z.
  Variable w : sequence_state Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation start := ((w,None : option Id),None : option Id).
  Local Notation finish r := ((w,result_channel r),pending_error r).
  Local Notation answer := (item_result fault items j).
  Local Notation initial := (storage w).
  Local Notation after := (storage (pair_boundary outside fault w y answer)).
  Local Notation dead := (candidates (objects w)
    (projection_roots (outside ⊎ {[+ y +]}) fault (output_identity answer))).
  Local Notation row q := (published γ η x q header family items).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Local Notation token := (machine_token (W := result_world (sequence_state Id) Id) (Id := Id)).
  Local Notation run δ n := (program_wp (return_model model) δ (Running [x] (project_item n))).

  Theorem wp_project_twice δ p q :
    at_index items i = Some y ->
    token δ start -∗ two_roots initial x x -∗ row p -∗ row q -∗
    run δ i (λ first,
      ⌜first = Returned 0%Z⌝ ∗ token δ (finish (Returned y)) ∗
      (∀ ε, token ε start -∗ run ε j (λ second,
        ⌜second = result_status answer⌝ ∗ token ε (finish answer) ∗
        two_roots initial y (output_identity answer) ∗ row (p+q))))%I.
  Proof.
    iIntros (Hi) "Ht [Hx Hs] Hp Hq".
    iPoseProof (wp_project γ η (outside ⊎ {[+ x +]}) fault model δ w x p header family
      items i eq_refl with "Ht Hs Hp") as "Hwp".
    iEval (rewrite /item_result Hi) in "Hwp".
    iApply (program_wand with "Hwp"). iIntros (first) "($ & $ & Hs & Hp)".
    iDestruct (swap_inputs initial x y with "[$Hx $Hs]") as "[Hy Hs]".
    iIntros (ε) "Ht".
    iPoseProof (wp_project γ η (outside ⊎ {[+ y +]}) fault model ε w x q header family
      items j eq_refl with "Ht Hs Hq") as "Hwp".
    iApply (program_wand with "Hwp"). iIntros (second) "($ & $ & Hs & Hq)".
    iCombine "Hp Hq" as "Hrow". by iFrame.
  Qed.

  Theorem wp_project_twice_collect δ :
    consistent initial -> payloads initial !! x = Some (header,Published family items) ->
    at_index items i = Some y ->
    token δ start -∗ two_roots initial x x -∗ sequence_snapshot γ η initial -∗
    run δ i (λ first,
      ⌜first = Returned 0%Z⌝ ∗ token δ (finish (Returned y)) ∗
      (∀ ε, token ε start -∗ run ε j (λ second,
        ⌜second = result_status answer⌝ ∗ token ε (finish answer) ∗
        two_roots after y (output_identity answer) ∗
        sequence_snapshot γ η after ∗ retired_facts γ dead)))%I.
  Proof.
    iIntros (Hvalid Hrow Hi) "Ht Hs Hsnapshot".
    iDestruct (snapshot_row _ _ _ _ _ _ _ Hvalid Hrow with "Hsnapshot") as "[Hrow Hclose]".
    iEval (rewrite (fractional_half _ _ _ (published_as_fractional γ η x 1 header family items)))
      in "Hrow".
    iDestruct "Hrow" as "[Hp Hq]".
    iPoseProof (wp_project_twice δ _ _ Hi with "Ht Hs Hp Hq") as "Hwp".
    iApply (program_wand with "Hwp"). iIntros (first) "($ & $ & Hcall)".
    iIntros (ε) "Ht". iPoseProof ("Hcall" with "Ht") as "Hwp".
    iApply (program_update_wand with "Hwp").
    iIntros (second) "($ & $ & (Hy & Hs & Hfault & Hout) & Hrow)".
    iEval (rewrite Qp.div_2) in "Hrow".
    iDestruct ("Hclose" with "Hrow") as "Hsnapshot".
    iMod (sweep_snapshot with "Hs Hsnapshot") as "(Hs & Hsnapshot & Hdead)".
    iModIntro. by iFrame.
  Qed.
End Twice.

(* This also initializes the two-receiver precondition when callers
   alias. Outside roots remain independently available to the host. *)
Lemma prepare_two_projections `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id)} outside fault x (w : sequence_state Id) :
  heap_closed (objects w) -> consistent (storage w) -> rooted (objects w) outside ->
  live (objects w) fault -> live (objects w) x ->
  ⊢ |==> ∃ γ η, two_roots γ η outside fault (storage w) x x ∗
    sequence_snapshot γ η (storage w) ∗ ([∗ mset] z ∈ outside, root γ z).
Proof.
  intros Hclosed Hvalid Houtside Hfault Hx.
  have Hmore : rooted (objects w) (outside ⊎ {[+ x +]}).
  { intros y. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
    intros [Hy| ->]; first by apply Houtside. done. }
  iMod (prepare_projection _ _ _ w Hclosed Hvalid Hmore Hfault Hx)
    as (γ η) "(Hs & Hsnapshot & Hroots)".
  iEval (rewrite big_sepMS_disj_union big_sepMS_singleton) in "Hroots".
  iDestruct "Hroots" as "[Houtside Hx]".
  iModIntro. iExists γ, η. by iFrame.
Qed.
