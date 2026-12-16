From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Construction Objects SequenceStorage
  BuilderProfile Packing.
From SnakeEyes.Iris Require Import ArgumentList Ownership RootList BuilderExample
  PackState PackProjection.

(* Start with a live list x. Retrieve the same cached empty tuple
   twice. Pack x twice using its only caller root, surrender that root
   and reacquire x through slot 1. A subsequent three-word request
   exceeds the budget but must leave the caller roots untouched. *)
Theorem scenario `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_varG Σ (option nat)} :
  ⊢ |==> ∃ γ η ρ empty w x,
    packing_state small_budget γ η ρ empty w (Some 4) ∗
    root γ empty ∗ root γ empty ∗ root γ x ∗
    ⌜∃ t, contents (arrays (builder_model small_budget)) TuplePayload w t = Some [x;x]⌝.
Proof.
  iMod (build_and_promote ListPayload) as (γ η ρ start x) "(Hw & Hx & Ha & Hb & _)".
  iMod (reserve_empty small_budget γ η ρ start with "Hw") as "Hw".
  set empty := fresh_sequence start.
  set before := assembled small_budget [] start.
  iMod (release_inputs small_budget γ η ρ empty [3;3] before with "[Ha Hb] Hw") as "Hw".
  { rewrite /list_roots /=. by iFrame. }
  iMod (cached small_budget γ η ρ empty before with "Hw") as "[Hw Hfirst]".
  iMod (cached small_budget γ η ρ empty before with "Hw") as "[Hw Hsecond]".
  have Hne : [x;x] ≠ [] by done.
  iMod (project_packed small_budget γ η ρ empty [x;x] [x] before 1%Z x
    Hne eq_refl (covers_twice x) eq_refl with "[Hx] Hw") as "[Hw Hx]".
  { rewrite /list_roots /=. by iFrame. }
  set after := assembled small_budget [x;x] before.
  iMod (allocation_error small_budget γ η ρ empty [x;empty;x] [empty;x] after
    with "[Hfirst Hx] Hw") as "[Hloans Hw]"; try done.
  { intros p. rewrite !elem_of_cons. tauto. }
  { rewrite /list_roots /=. by iFrame. }
  iDestruct "Hloans" as "(Hfirst & Hx & _)".
  iModIntro. iExists γ,η,ρ,empty,after,x. iFrame.
  iPureIntro. exists (fresh_sequence before). eapply public_contents. apply public_ready.
Qed.
