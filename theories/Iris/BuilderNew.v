From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage BuilderProfile.
From SnakeEyes.Iris Require Import Contract Reference Ownership Construction SequenceStorage
  GraphHandles GraphIndicator GraphRoots Realization BuilderState.
Local Open Scope Z_scope.

Section Create.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation state := (builder_runtime policy γ η ρ).
  Local Notation handle := (graph_handle γ).
  Local Notation same := (@eq (option Id)).

  Definition retain_item : binding Σ Id (option Id).
  Proof.
    refine {| run := λ y Φ, run (graph_pin γ) (Some y) Φ |}.
    iIntros (y Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_retain_item : realizable retain_item.
  Proof. intros y Φ. apply (realize_pin γ (Some y)). Qed.

  Lemma builder_retain :
    ⊢ retain_item_spec state same handle handle retain_item.
  Proof.
    iIntros "!>" (p y w err) "[-> Hy] Hw".
    iDestruct "Hw" as (rs) "((%Hc & Hs & Hm) & Hr)".
    iDestruct (root_live with "Hs Hy") as %Hy.
    iApply (run_pin γ _ _ _ _ Hy with "Hs"). iIntros "Hs Href".
    iSplit; first done. iSplitL "Hy"; first by iFrame.
    iSplitL "Href"; first by iFrame. iExists _. by iFrame.
  Qed.

  Context `{!Infinite Id}.
  Variable family : array_kind.
  Local Notation header := (fresh_header (builder_effects policy) family).
  Local Notation after := (new_slots policy family).
  Local Notation failure := (size_failure policy family).

  (* Allocation reads the current domain and reserves a previously
     unused identity. Even an empty tuple is fresh in this profile. *)
  Definition allocate_slots : binding Σ Z (option Id).
  Proof.
    refine {| run := λ n Φ, (∃ w rs,
      ⌜0 <= n⌝ ∗ ⌜is_class (sequence_heap w) (payload_class policy family)⌝ ∗
      sequence_store γ η w rs ∗
      (sequence_store γ η (after n w) (rs ⊎ {[+ fresh_sequence w +]}) -∗
       builder γ η (fresh_sequence w) header family (vacant n) -∗ Φ (Some (fresh_sequence w))))%I |}.
    iIntros (n Φ Ψ) "H Hk". iDestruct "H" as (w rs) "(%Hn & %Hcls & Hs & H)".
    iExists w, rs. iFrame. do 2 (iSplit; first done).
    iIntros "Hs Hb". iApply "Hk". by iApply ("H" with "Hs Hb").
  Defined.

  Lemma realize_allocate : realizable allocate_slots.
  Proof.
    iIntros (n Φ) "H". iDestruct "H" as (w rs) "(%Hn & %Hcls & Hs & Hk)".
    iMod (create_builder (builder_effects policy) γ η w rs _ family n Hn
      (fresh_sequence_absent w) Hcls with "Hs") as "(Hs & Hb & _)".
    iModIntro. iExists (Some (fresh_sequence w)). by iApply ("Hk" with "Hs Hb").
  Qed.

  Definition builder_new : binding Σ Z (option Id).
  Proof.
    refine {| run := λ n Φ, match failure n with
      | Some why => run (graph_raise γ ρ) (Some (build_fault policy why)) (λ _, Φ None)
      | None => run allocate_slots n Φ
      end |}.
    iIntros (n Φ Ψ) "H Hk". destruct (failure n).
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_new : realizable builder_new.
  Proof.
    intros n Φ.
    rewrite /builder_new /=. destruct (failure n) as [why|]; last apply realize_allocate.
    iIntros "H". iMod (realize_raise γ ρ (Some (build_fault policy why)) (λ _, Φ None) with "H") as (_) "H". by iExists None.
  Qed.

  Lemma run_new_slots w n :
    failure n = None -> state w None -∗
    run builder_new n (λ v, ⌜v = Some (fresh_sequence w)⌝ ∗
      private_payload γ η family (fresh_sequence w) (fresh_sequence w) (vacant n) ∗
      state (after n w) None)%I.
  Proof.
    iIntros (Hsize) "Hw".
    iDestruct (payload_class_valid policy γ η ρ w None family with "Hw") as %Hcls.
    iDestruct "Hw" as (rs) "[Hs Hr]". rewrite /builder_new /= Hsize.
    iExists w, rs. iFrame "Hs". iSplit; first by iPureIntro; apply size_accepted in Hsize; lia.
    iSplit; first done. iIntros "Hs Hb".
    iSplit; first done. iSplitL "Hb"; last by iExists _; iFrame.
    iSplit; first done. iExists header. done.
  Qed.

  Lemma run_new_failed n why (Φ : option Id -> iProp Σ) :
    failure n = Some why ->
    run (graph_raise γ ρ) (Some (build_fault policy why)) (λ _, Φ None) -∗
    run builder_new n Φ.
  Proof. intros Hsize. rewrite /builder_new /= Hsize. iIntros "$". Qed.

  Lemma builder_create :
    ⊢ create_spec (builder_model policy) state (@eq Z) same (λ _, emp%I)
      (private_payload γ η) family builder_new.
  Proof.
    iIntros "!>" (i n w ->) "Hw". destruct (failure n) as [why|] eqn:Hsize.
    - iApply (run_new_failed _ _ _ Hsize).
      iPoseProof (run_build_failure policy γ η ρ w why with "Hw") as "H".
      iApply (run_wand with "H"). iIntros (_) "Hw".
      iExists (Raised (build_fault policy why)), w. iSplit; last by iFrame.
      iPureIntro. by apply size_rejected.
    - iDestruct (payload_class_valid policy γ η ρ w None family with "Hw") as %Hcls.
      iPoseProof (run_new_slots w n Hsize with "Hw") as "H".
      iApply (run_wand with "H"). iIntros (v) "(-> & Hb & Hw)".
      iExists (Returned (fresh_sequence w)), (after n w).
      iSplit; first by iPureIntro; apply new_slots_created.
      iFrame "Hw". iExists (fresh_sequence w). by iFrame.
  Qed.
End Create.
