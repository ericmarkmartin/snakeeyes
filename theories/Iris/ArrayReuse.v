From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  Length SequenceIterator ArrayResize HintExample ArrayDrainExample ArrayClient ArrayEnd ArraySource.
From SnakeEyes.Iris Require Import Contract Methods Ownership RootedOperation ObjectCall
  Publication Realization RealizeEffects RealizeOwned GraphTransition RootExchange
  SequenceIteratorLink PoolCall HintExample ArrayClient ArrayEnd Collections.
From SnakeEyes.Runtime Require Import ArrayReuse.
From SnakeEyes.Iris Require Import ArraySource.

Section Reuse.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Local Notation hold := (root γ).
  Local Notation current := (runtime γ η).
  Local Notation account := (RootExchange.account γ pool η kept).

  (* This finite fixture retains one completed snapshot at a time. The
     release takes its root and also removes all slots of that snapshot
     from the world's root account, including any duplicate references. *)
  Definition release := exchange γ pool η kept
    (λ x w err, (tt,discard_current x w,err)) (λ x, [x]) (λ _, []).

  Lemma retire w err x xs :
    output w = Some (x,xs) ->
    hold x -∗ current w err -∗
    run release x (λ _, current (discard w) err ∗ ⌜kept w = xs ++ kept (discard w)⌝).
  Proof.
    iIntros (Hout) "Hx [_ Hw]". iExists w,err. iFrame "Hw".
    iSplitL "Hx"; first by rewrite RootExchange.one.
    iIntros "Hw _". iEval (rewrite /= (discarded _ _ _ Hout)) in "Hw". iFrame. iPureIntro.
    exact (proj1 (dispose _ _ _ Hout)).
  Qed.

  Lemma release_snapshot w err x xs :
    output w = Some (x,xs) ->
    hold x -∗ current w err ==∗ current (discard w) err.
  Proof.
    iIntros (Hout) "Hx Hw". have Hrelease : realizable release.
    { apply realize_exchange. exact pool_live. }
    iPoseProof (retire _ _ _ _ Hout with "Hx Hw") as "H".
    iMod (Hrelease x _ with "H") as (_) "[$ _]". done.
  Qed.

  Lemma tuple_then_list :
    hold Source -∗ current (start sample) None ==∗
      hold Source ∗ hold Target ∗ current empty_result None.
  Proof.
    iIntros "Hsrc Hw".
    iMod (exact_call γ η base Available zero TuplePayload (start sample)
      (Returned Value) packed_result tuple_aliases with "Hsrc Hw")
      as "(Hsrc & [_ Htuple] & Hw)".
    iMod (release_snapshot packed_result None Value sample eq_refl with "Htuple Hw") as "Hw".
    iMod (exact_call γ η base Available zero ListPayload exhausted_source
      (Returned Target) empty_result second_list with "Hsrc Hw") as "($ & [_ $] & $)".
    done.
  Qed.
End Reuse.

Section Initialized.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable base : collection_model world obj obj.

  Lemma twice :
    ⊢ |==> ∃ γ η, root γ Source ∗ root γ Target ∗ runtime γ η empty_result None ∗
      ⌜observe ListPayload empty_result Target = Some []⌝.
  Proof.
    iMod (ArrayEnd.initialize sample) as (names cell) "[Hsrc Hw]".
    iPoseProof (initial names cell sample with "Hw") as "Hw".
    iMod (tuple_then_list names cell base with "Hsrc Hw") as "(Hsrc & Hlist & Hw)".
    iModIntro. iExists names,cell. iFrame. iPureIntro. exact (proj1 (proj2 (proj2 visible))).
  Qed.
End Initialized.
