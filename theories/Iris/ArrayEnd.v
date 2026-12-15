From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  Length SequenceIterator ArrayResize HintExample ArrayDrainExample ArrayClient ArrayEnd.
From SnakeEyes.Iris Require Import Contract Methods Ownership RootedOperation ObjectCall
  Publication Realization RealizeEffects RealizeOwned GraphTransition RootExchange
  SequenceIteratorLink PoolCall HintExample ArrayClient.

Section Completion.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation state := (GraphTransition.state (W:=world) γ pool η).
  Local Notation runtime := (account γ pool η kept).
  Local Notation worker := (ArrayClient.entry γ η).
  Local Notation raw f n k := (publish_binding (worker f n k) publish_logical).
  Local Notation entry f n k :=
    (owned_binding (E:=obj) (@eq (option obj)) loan (raw f n k)).
  Local Notation action f n k := (collect_call (profile base f n) (sequence_op k)).

  Lemma realization f n kind : realizable (raw f n kind).
  Proof.
    apply realize_publication; first exact (ArrayClient.realize γ η f n kind).
    iIntros ([v|e] Φ) "H"; [by iExists (Some v)|by iExists None].
  Qed.

  Lemma selected f n kind x w :
    routed (observer base) custom kind w x ->
    loan x x -∗ runtime w None -∗
    run (entry f n kind) x (unary_post runtime loan (action f n kind) x x w).
  Proof.
    iIntros (Hroute) "Hx Hw".
    iApply (publish_selected (protocol f n) (observer base) custom runtime hold kind
      (worker f n kind) x w Hroute (exact_result base f n kind x w) with "[] Hx Hw").
    iPoseProof (implementation γ η f n) as "#H". iApply ("H" $! kind).
  Qed.

  Lemma run_selected f n kind x w :
    routed (observer base) custom kind w x ->
    hold x -∗ runtime w None ==∗ ∃ out after,
      ⌜action f n kind x w out after⌝ ∗ hold x ∗ success_refs hold out ∗
        runtime after (pending out).
  Proof.
    iIntros (Hroute) "Hx Hw".
    iPoseProof (selected f n kind x w Hroute with "[Hx] Hw") as "H"; first by iFrame.
    iMod (run_owned _ _ (raw f n kind) x _ (realization f n kind) with "H")
      as (r v) "[Href H]".
    iDestruct "H" as (after Hstep) "[[_ Hx] Hw]".
    iModIntro. iExists r,after. iFrame. iSplit; first done.
    destruct r as [y|e]; last done. by iDestruct "Href" as (p _) "[_ $]".
  Qed.

  Lemma computed f n kind xs out after :
    effect_at (collect_iterator (protocol f n) kind Source) (start xs) out after ->
    hold Source -∗ state (start xs) None ==∗
      hold Source ∗ success_refs hold out ∗ state after (pending out) ∗ roots γ (kept after).
  Proof.
    intros Hcall. have Hroute : routed (observer base) custom kind (start xs) Source.
    { destruct kind; [done|by split]. }
    iIntros "Hx Hw". iMod (run_selected f n kind Source (start xs) Hroute
      with "Hx [Hw]") as (r last Hstep) "(Hx & Hr & Hw & Hslots)".
    { iFrame. rewrite /kept /= RootExchange.none. done. }
    apply (SequenceIterator.selected _ _ _ _ _ _ _ _ Hroute) in Hstep as [Hrun _].
    apply Hcall in Hrun as [-> ->]. by iFrame.
  Qed.

  Lemma tuple_aliased :
    hold Source -∗ state (start sample) None ==∗
      hold Source ∗ hold Value ∗ state packed_result None ∗
      hold Item ∗ hold Item ∗ hold Iterator.
  Proof.
    iIntros "Hx Hw". iMod (computed Available zero TuplePayload sample
      (Returned Value) packed_result tuple_aliases with "Hx Hw") as "($ & $ & $ & H)".
    change (kept packed_result) with [Item;Item;Iterator].
    by rewrite RootExchange.more RootExchange.more RootExchange.one.
  Qed.

  Lemma list_aliased :
    hold Source -∗ state (start sample) None ==∗
      hold Source ∗ hold Target ∗ state listed_result None ∗
      hold Item ∗ hold Item ∗ hold Iterator.
  Proof.
    iIntros "Hx Hw". iMod (computed Available zero ListPayload sample
      (Returned Target) listed_result list_aliases with "Hx Hw") as "($ & $ & $ & H)".
    change (kept listed_result) with [Item;Item;Iterator].
    by rewrite RootExchange.more RootExchange.more RootExchange.one.
  Qed.

  Lemma failed_tuple :
    hold Source -∗ state (start pair_input) None ==∗
      hold Source ∗ state ArrayDrainExample.retired (Some Overflow) ∗ hold Item.
  Proof.
    iIntros "Hx Hw". iMod (computed (Retire Grow) ArrayDrainExample.one TuplePayload
      pair_input (Raised Overflow) ArrayDrainExample.retired tuple_failure with "Hx Hw") as "($ & _ & $ & H)".
    change (kept ArrayDrainExample.retired) with [Item]. by rewrite RootExchange.one.
  Qed.

  Lemma failed_list :
    hold Source -∗ state (start [Item]) None ==∗ hold Source ∗ state disposed (Some Overflow).
  Proof.
    iIntros "Hx Hw". iMod (computed (Refuse Trim) eight ListPayload
      [Item] (Raised Overflow) disposed list_failure with "Hx Hw") as "($ & _ & $ & _)". done.
  Qed.
End Completion.

Section Bootstrap.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable base : collection_model world obj obj.

  Lemma initialize xs :
    ⊢ |==> ∃ γ η, root γ Source ∗ GraphTransition.state γ pool η (start xs) None.
  Proof.
    iMod (start_pool pool (start xs) {[+ Source +]} pool_closed
      (λ x _, pool_live x)) as (names cell) "[Hw Hsrc]".
    rewrite big_sepMS_singleton. iModIntro. iExists names,cell. by iFrame.
  Qed.

  Lemma construct_tuple :
    ⊢ |==> ∃ γ η, root γ Source ∗ root γ Value ∗
       GraphTransition.state γ pool η packed_result None ∗
       root γ Item ∗ root γ Item ∗ root γ Iterator.
  Proof.
    iMod (initialize sample) as (γ η) "[Hsrc Hw]".
    iExists γ,η. iApply (tuple_aliased γ η base with "Hsrc Hw").
  Qed.

  Lemma construct_list :
    ⊢ |==> ∃ γ η, root γ Source ∗ root γ Target ∗
       GraphTransition.state γ pool η listed_result None ∗
       root γ Item ∗ root γ Item ∗ root γ Iterator.
  Proof.
    iMod (initialize sample) as (γ η) "[Hsrc Hw]".
    iExists γ,η. iApply (list_aliased γ η base with "Hsrc Hw").
  Qed.
End Bootstrap.
