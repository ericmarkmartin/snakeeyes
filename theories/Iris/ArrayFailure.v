From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  Length SequenceIterator HintExample ArrayDrainExample ArrayClient ArrayEnd ArraySource
  ArrayExecution ArrayOrder ArrayAvailable ArrayResize ArraySchedule ArrayAbort ArrayFailure.
From SnakeEyes.Iris Require Import Methods Ownership GraphTransition RootExchange
  HintExample ArrayClient ArrayEnd ArraySource ArrayExecution.

Section Execute.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Local Notation hold := (root γ).
  Local Notation state := (GraphTransition.state (W:=world) γ pool η).

  Lemma interrupted f n k xs e :
    forecast f n k (length xs) = Some e ->
    hold Source -∗ state (start xs) None ==∗ ∃ after,
      ⌜evaluate f n k (start xs) = (Raised e,after) ∧ cancelled f n k xs e after⌝ ∗
      hold Source ∗ state after (Some e) ∗ roots γ (withheld f n k xs).
  Proof.
    intros Hfault. destruct (initial_failure f n k xs e Hfault) as (after & Hrun & Hstop).
    iIntros "Hx Hw". iMod (initial_result γ η base f n k xs with "Hx Hw") as "H".
    iModIntro. iExists after. iSplit; first done.
    have Hroots := outstanding _ _ _ _ _ _ Hstop.
    iEval (rewrite Hrun /= Hroots) in "H". by iDestruct "H" as "($ & _ & $ & $)".
  Qed.

  (* All previously installed occurrences are retained by the service
     on Retire, even when they alias the discarded overflow item. *)
  Lemma growth f n k xs x rest :
    blocks f Grow = true -> length xs = slots k n ->
    hold Source -∗ state (start (xs ++ x :: rest)) None ==∗ ∃ after,
      ⌜output after = None ∧ kept after = saved_prefix f xs ∧
        input after = rest ∧ drops (events after) = [(x,Overflow)]⌝ ∗
      hold Source ∗ state after (Some Overflow) ∗ roots γ (saved_prefix f xs).
  Proof.
    iIntros (Hblock Hsize) "Hx Hw".
    have Hfault := growth_fault f n k xs x rest Hblock Hsize.
    iMod (interrupted _ _ _ _ _ Hfault with "Hx Hw") as (after [Hrun Hstop]) "(Hx & Hw & Hr)".
    have Hout := growth_outcome f n k xs x rest after Hblock Hsize Hstop.
    have Hroots := outstanding _ _ _ _ _ _ Hstop.
    rewrite (proj1 (proj2 Hout)) in Hroots.
    iModIntro. iExists after. iSplit; first done. iFrame "Hx Hw". by rewrite Hroots.
  Qed.

  Lemma exhausted f n k xs e :
    blocks f Grow = false -> forecast f n k (length xs) = Some e ->
    hold Source -∗ state (start xs) None ==∗ ∃ after,
      ⌜output after = None ∧ kept after = saved_prefix f xs ∧
        input after = [] ∧ drops (events after) = []⌝ ∗
      hold Source ∗ state after (Some e) ∗ roots γ (saved_prefix f xs).
  Proof.
    iIntros (Hblock Hfault) "Hx Hw".
    iMod (interrupted _ _ _ _ _ Hfault with "Hx Hw") as (after [_ Hstop]) "(Hx & Hw & Hr)".
    iModIntro. iExists after. iSplit; first by iPureIntro; eapply exhausted_outcome.
    iFrame "Hx Hw". by iEval (rewrite /withheld Hblock) in "Hr".
  Qed.

  Lemma within_capacity f n k xs :
    forecast f n k (length xs) = None ->
    hold Source -∗ state (start xs) None ==∗ ∃ y after,
      ⌜evaluate f n k (start xs) = (Returned y,after) ∧
        Indexed.contents (arrays (observer base)) k after y = Some xs ∧
        input after = []⌝ ∗
      hold Source ∗ hold y ∗ state after None ∗ roots γ xs.
  Proof.
    intros H. destruct (no_failure f n k (start xs) base H)
      as (y & after & Hrun & Hout & Hempty & Hkept).
    change (kept after = xs ++ []) in Hkept. rewrite app_nil_r in Hkept.
    iIntros "Hx Hw". iMod (initial_result γ η base f n k xs with "Hx Hw") as "H".
    iModIntro. iExists y,after. iSplit; first done.
    by iEval (rewrite Hrun /= Hkept) in "H".
  Qed.
End Execute.


Section Aliases.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.

  (* An estimate of one reserves two slots in the list profile. The
     third alias cannot be stored, and the source itself is still unread. *)
  Lemma repeated_item (base : collection_model world obj obj) :
    ⊢ |==> ∃ γ η after,
      ⌜output after = None ∧ kept after = [Item;Item] ∧
        input after = [Source] ∧ drops (events after) = [(Item,Overflow)]⌝ ∗
      root γ Source ∗ GraphTransition.state γ pool η after (Some Overflow) ∗
      root γ Item ∗ root γ Item.
  Proof.
    iMod (initialize [Item;Item;Item;Source]) as (γ η) "[Hx Hw]".
    iMod (growth γ η base (Retire Grow) ArrayDrainExample.one ListPayload [Item;Item] Item [Source]
      eq_refl eq_refl with "Hx Hw") as (after) "(% & Hx & Hw & Hr)".
    iModIntro. iExists γ,η,after. iFrame "Hx Hw". iSplit; first done.
    change (saved_prefix (Retire Grow) [Item;Item]) with [Item;Item].
    by iEval (rewrite RootExchange.more RootExchange.one) in "Hr".
  Qed.
End Aliases.
