From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits ParseChoice.
From SnakeEyes.Iris Require Import Contract ParseUnits.

Section Choice.
  Context {Σ : gFunctors} {A B Y Z D F : Type}.
  Variable first : A -> D -> cell_state Y -> iProp Σ.
  Variable second : B -> F -> cell_state Z -> iProp Σ.

  Definition mixed_slot (a : A + B) (d : D + F) (s : cell_state (Y + Z)) :=
    match a,d with
    | inl k,inl p =>
        match s with
        | Unchanged => first k p Unchanged
        | Refused => first k p Refused
        | Stored (inl y) => first k p (Stored y)
        | Disposed (inl y) => first k p (Disposed y)
        | _ => False%I
        end
    | inr k,inr p =>
        match s with
        | Unchanged => second k p Unchanged
        | Refused => second k p Refused
        | Stored (inr z) => second k p (Stored z)
        | Disposed (inr z) => second k p (Disposed z)
        | _ => False%I
        end
    | _,_ => False%I
    end.

  Lemma slots_left us ds ss :
    slots mixed_slot (inl <$> us) (inl <$> ds) (map_cell inl <$> ss) ⊣⊢ slots first us ds ss.
  Proof.
    revert ds ss. induction us as [|a us IH]; intros [|d ds] [|s ss]; simpl; try done.
    destruct s; simpl; by rewrite IH.
  Qed.

  Lemma slots_right us ds ss :
    slots mixed_slot (inr <$> us) (inr <$> ds) (map_cell inr <$> ss) ⊣⊢ slots second us ds ss.
  Proof.
    revert ds ss. induction us as [|a us IH]; intros [|d ds] [|s ss]; simpl; try done.
    destruct s; simpl; by rewrite IH.
  Qed.

  Context {W O H E : Type}.
  Variable l : unit_model W O A Y E.
  Variable r : unit_model W O B Z E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable visit_l : binding Σ (D * H) (unit_result Y E).
  Variable visit_r : binding Σ (F * H) (unit_result Z E).
  Variable undo_l : binding Σ D unit.
  Variable undo_r : binding Σ F unit.

  Definition visit : binding Σ ((D + F) * H) (unit_result (Y + Z) E).
  Proof.
    refine {| run := λ a Φ, match a.1 with
      | inl p => run visit_l (p,a.2) (λ out, Φ (inject inl out))
      | inr p => run visit_r (p,a.2) (λ out, Φ (inject inr out))
      end |}.
    iIntros ([[p|p] h] Φ Ψ) "H Hk"; iApply (run_wand with "H");
      iIntros (out) "H"; by iApply "Hk".
  Defined.

  Definition undo : binding Σ (D + F) unit.
  Proof.
    refine {| run := λ d Φ, match d with
      | inl p => run undo_l p Φ
      | inr p => run undo_r p Φ
      end |}.
    iIntros ([p|p] Φ Ψ) "H Hk"; by iApply (run_wand with "H Hk").
  Defined.

  (* A successful unit keeps its original linear rollback proof.
     A failed unit may already have modified its own C destination.
     No tag admits storage or output from the other family. *)
  Theorem combine_visits_for pl pr :
    visit_spec_for l runtime receiver first visit_l undo_l pl -∗
    visit_spec_for r runtime receiver second visit_r undo_r pr -∗
    visit_spec_for (choice l r) runtime receiver mixed_slot visit undo (requirements pl pr).
  Proof.
    iIntros "#Hl #Hr !>" ([p|p] h [a|a] x w Hok) "Hd Hh Hw"; try done.
    - iApply (run_wand with "(Hl [//] Hd Hh Hw)").
      iIntros ([[y flag]|[partial e]]) "H"; iDestruct "H" as (after Hstep) "(Hh & Hw & Hs)";
        iExists after; iSplit.
      + iPureIntro. apply left_step. by exists (Returned (y,flag)).
      + iFrame "Hh Hw". by destruct flag.
      + iPureIntro. apply left_step. by exists (Raised (partial,e)).
      + iFrame "Hh Hw". by destruct partial.
    - iApply (run_wand with "(Hr [//] Hd Hh Hw)").
      iIntros ([[z flag]|[partial e]]) "H"; iDestruct "H" as (after Hstep) "(Hh & Hw & Hs)";
        iExists after; iSplit.
      + iPureIntro. apply right_step. by exists (Returned (z,flag)).
      + iFrame "Hh Hw". by destruct flag.
      + iPureIntro. apply right_step. by exists (Raised (partial,e)).
      + iFrame "Hh Hw". by destruct partial.
  Qed.

  Theorem combine_visits :
    visit_spec l runtime receiver first visit_l undo_l -∗
    visit_spec r runtime receiver second visit_r undo_r -∗
    visit_spec (choice l r) runtime receiver mixed_slot visit undo.
  Proof.
    iIntros "Hl Hr".
    iPoseProof (combine_visits_for (λ _ _ _, True) (λ _ _ _, True)
      with "[Hl] [Hr]") as "#H"; [by iApply restrict_visit|by iApply restrict_visit|].
    iIntros "!>" (d h a x w) "Hd Hh Hw". iApply ("H" with "[] Hd Hh Hw").
    by destruct a.
  Qed.

  Context {N : Type}.
  Variable name : N -> text -> iProp Σ.

  Theorem implement_choice_for pl pr count start :
    start_spec (choice l r) runtime receiver name count start -∗
    visit_spec_for l runtime receiver first visit_l undo_l pl -∗
    visit_spec_for r runtime receiver second visit_r undo_r pr -∗
    tuple_spec_for (choice l r) runtime receiver mixed_slot name
      (safe_profile (choice l r) (requirements pl pr) count) (tuple_binding visit undo start).
  Proof.
    iIntros "Hstart Hl Hr". iApply (implement_tuple_for with "Hstart").
    by iApply (combine_visits_for with "Hl Hr").
  Qed.

  Theorem implement_choice count start :
    start_spec (choice l r) runtime receiver name count start -∗
    visit_spec l runtime receiver first visit_l undo_l -∗
    visit_spec r runtime receiver second visit_r undo_r -∗
    tuple_spec (choice l r) runtime receiver mixed_slot name count
      (tuple_binding visit undo start).
  Proof.
    iIntros "Hstart Hl Hr". iApply (implement_tuple with "Hstart").
    by iApply (combine_visits with "Hl Hr").
  Qed.
End Choice.
