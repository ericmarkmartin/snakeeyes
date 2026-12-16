From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed Construction SequenceStorage
  BuilderProfile Packing BuildValue.
From SnakeEyes.Iris Require Import ArgumentList Ownership RootList BuilderState BuilderExample
  PackState ObjectReserve ObjectExecution.

Section Scenario.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_varG Σ (option nat)}.
  Local Notation view := (arrays (builder_model small_budget)).
  Local Notation runtime γ η ρ empty := (state small_budget γ η ρ empty 3 4).

  Lemma start :
    ⊢ |==> ∃ γ η ρ empty w x,
      runtime γ η ρ empty w None ∗ root γ x ∗ root γ 3.
  Proof.
    iMod (build_and_promote ListPayload) as (γ η ρ start x) "(Hw & Hx & Ha & Hb & _)".
    iMod (reserve_empty small_budget γ η ρ start with "Hw") as "[Hw Hcache]".
    set empty := fresh_sequence start.
    set before := assembled small_budget [] start.
    iDestruct (error_reserve_live small_budget γ η ρ before None 4 with "Hw") as %Herror;
      first by left.
    iDestruct "Hw" as (rs) "((%Hc & Hs & Hmap) & Hr)".
    iMod (root_acquire _ _ _ _ Herror with "Hs") as "[Hs He]".
    iModIntro. iExists γ, η, ρ, empty, before, x.
    iAssert (builder_runtime small_budget γ η ρ before None) with "[Hs Hmap Hr]" as "Hw".
    { iExists (rs ⊎ {[+ 4 +]}). iFrame "Hr Hs Hmap". done. }
    by iFrame "Hw Hcache Hx Ha Hb He".
  Qed.

  (* The new reference returned by S becomes the transferred N in
     (S:N). The over-budget call consumes the tuple and two roots to
     None while preserving the sole loan to the original argument. *)
  Theorem mixed_transfers :
    ⊢ |==> ∃ γ η ρ empty w x,
      runtime γ η ρ empty w (Some 4) ∗ root γ x ∗
      ⌜∃ t, contents view TuplePayload w t = Some [x;x]⌝.
  Proof.
    iMod start as (γ η ρ empty w x) "(Hw & Hx & Ha)".
    iMod (object_execution small_budget γ η ρ empty 3 4 [] Automatic [] [] w
      eq_refl (covers_self _) with "[] [] Hw") as "(_ & _ & Hw & Hb)";
        [by rewrite /list_roots /=|by rewrite /list_roots /=|].
    iMod (object_execution small_budget γ η ρ empty 3 4 [83%Z] Automatic [(Retain,x)] [x] w
      eq_refl (covers_self _) with "[Hx] [] Hw") as "(_ & [Hx _] & Hw & Hnew)".
    - rewrite /list_roots /=. by iFrame.
    - by rewrite /list_roots /=.
    - iMod (object_execution small_budget γ η ρ empty 3 4 [40;83;58;78;41]%Z
        ExplicitTuple [(Retain,x);(Transfer,x)] [x] w eq_refl (covers_self _)
        with "[Hx] [Hnew] Hw") as "(_ & [Hx _] & Hw & Htuple)".
      + rewrite /list_roots /=. by iFrame.
      + rewrite /list_roots /=. by iFrame.
      + set after := assembled small_budget [x;x] w.
        iMod (object_execution small_budget γ η ρ empty 3 4 [78;79;78;78]%Z
          Automatic [(Transfer,fresh_sequence w);(Retain,x);(Transfer,3);(Transfer,3)]
          [x] after eq_refl (covers_self _) with "[Hx] [Htuple Ha Hb] Hw") as "(_ & [Hx _] & Hw & _)".
        * rewrite /list_roots /=. by iFrame.
        * rewrite /list_roots /=. by iFrame.
        * iModIntro. iExists γ, η, ρ, empty, after, x. iFrame "Hw Hx".
          iPureIntro. exists (fresh_sequence w). eapply public_contents. apply public_ready.
  Qed.
End Scenario.
