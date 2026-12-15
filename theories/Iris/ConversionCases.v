From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length
  Indexed Collections Sequence SequenceIterator ListConversion MappingOutput FastInput
  ConversionProgram ConversionDispatch HintExample ArrayResize ArrayDrainExample
  ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable.
From SnakeEyes.Runtime Require Import ConversionExample.
From SnakeEyes.Iris Require Import Contract Ownership Methods RootedOperation Publication
  Sequence GraphTransition RootExchange Realization ExchangeOperation ConversionProgram
  FastProgram MappingProgram HintExample ArrayClient ArrayEnd.
From SnakeEyes.Iris Require Import ConversionExample.

Section Cases.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Variable ops : sequence_ops world obj obj.
  Local Notation runtime := (account γ pool η kept).
  Local Notation hold := (root γ).
  Local Notation state := (GraphTransition.state (W:=world) γ pool η).
  Local Notation plain := (exact_array (observer base) ListPayload).
  Local Notation contents := (Indexed.contents (arrays (observer base)) ListPayload).

  Lemma initial xs :
    state (start xs) None -∗ runtime (start xs) None.
  Proof. iIntros "Hw". iFrame. rewrite /kept /= RootExchange.none. done. Qed.

  (* The method result, the first iterator, the inner iterator and
     the final installed occurrence of Iterator all share one identity. *)
  Lemma repeated :
    exact_dict base (start sample) Source = false ->
    hold Source -∗ state (start sample) None ==∗
      hold Source ∗ hold Target ∗ state listed_result None ∗
      hold Item ∗ hold Item ∗ hold Iterator.
  Proof.
    iIntros (Hother) "Hx Hw".
    iMod (run_method γ η base Available zero None overrides Keys Source (start sample)
      Hother with "Hx [Hw]") as "H"; first by iApply initial.
    iEval (rewrite aliased (proj1 alias_execution)) in "H".
    iDestruct "H" as "(Hx & Hy & Hw & Hslots)". iModIntro.
    iFrame "Hx Hy Hw". change (kept listed_result) with [Item;Item;Iterator].
    by rewrite RootExchange.more RootExchange.more RootExchange.one.
  Qed.

  (* Release of the raw method result prepends Source. The caller
     retains its own independent root for that same object. *)
  Lemma callback (n : length_value maximum) xs :
    exact_dict base (start xs) Source = false ->
    hold Source -∗ state (start xs) None ==∗ ∃ y after,
      ⌜mapping_answer base Available n None overrides Values Source (start xs) =
        (Returned y,after) ∧ contents after y = Some (Source :: xs) ∧ input after = []⌝ ∗
      hold Source ∗ hold y ∗ state after None ∗ hold Source ∗ roots γ xs.
  Proof.
    iIntros (Hother) "Hx Hw".
    iMod (run_method γ η base Available n None overrides Values Source (start xs)
      Hother with "Hx [Hw]") as "H"; first by iApply initial.
    destruct (exact_output n ListPayload (start (Source :: xs)) base)
      as (y & after & Hrun & Hout & He & Hkept).
    change (kept after = (Source :: xs) ++ []) in Hkept. rewrite app_nil_r in Hkept.
    iEval (rewrite reentered Hrun) in "H".
    iDestruct "H" as "(Hx & Hy & Hw & Hslots)". iModIntro. iExists y,after.
    iFrame "Hx Hy Hw". iSplit; first by iPureIntro; rewrite reentered Hrun; repeat split.
    by iEval (rewrite Hkept RootExchange.more) in "Hslots".
  Qed.

  (* The replacement fault is both pending and independently retained
     by the release service. The failed conversion supplies no list. *)
  Lemma diagnostic xs :
    exact_dict base (start xs) Source = false ->
    hold Source -∗ state (start xs) None ==∗
      hold Source ∗ state (saved [Other] (start xs)) (Some Other) ∗ hold Other.
  Proof.
    iIntros (Hother) "Hx Hw".
    iMod (run_method γ η base Available zero (Some TypeFault) overrides Values
      Source (start xs) Hother with "Hx [Hw]") as "H"; first by iApply initial.
    iEval (rewrite explained) in "H".
    iDestruct "H" as "(Hx & _ & Hw & Hslots)". iModIntro. iFrame "Hx Hw".
    change (kept (saved [Other] (start xs))) with [Other]. by rewrite RootExchange.one.
  Qed.

  Lemma again (n : length_value maximum) (msg : list Z) x w :
    plain w x = true ->
    hold x -∗ runtime w None ==∗
      ⌜fast_answer base ops Available n (Some TypeFault) x msg w = (Returned x,w)⌝ ∗
      hold x ∗ hold x ∗ runtime w None.
  Proof.
    iIntros (Hplain) "Hx Hw".
    iMod (run_fast γ η base ops Available n (Some TypeFault) x msg w with "Hx Hw") as "H".
    have Hresult := exact_identity base ops Available n (Some TypeFault) x msg w (or_introl Hplain).
    iModIntro. iSplit; first done. by iEval (rewrite Hresult) in "H".
  Qed.

  (* The first call constructs the list, the second call borrows the
     returned identity and duplicates its root despite a failing opener. *)
  Lemma twice (n : length_value maximum) (msg : list Z) xs :
    hold Source -∗ state (start xs) None ==∗ ∃ y after,
      ⌜fast_answer base ops Available n None Source msg (start xs) = (Returned y,after) ∧
        fast_answer base ops Available n (Some TypeFault) y msg after = (Returned y,after) ∧
        contents after y = Some xs⌝ ∗
      hold Source ∗ hold y ∗ hold y ∗ state after None ∗ roots γ xs.
  Proof.
    iIntros "Hx Hw".
    iMod (run_fast γ η base ops Available n None Source msg (start xs)
      with "Hx [Hw]") as "H"; first by iApply initial.
    destruct (exact_output n ListPayload (start xs) base)
      as (y & after & Hrun & Hout & He & Hkept).
    change (kept after = xs ++ []) in Hkept. rewrite app_nil_r in Hkept.
    have Hplain : plain after y = true.
    { change (observe ListPayload after y = Some xs) in Hout.
      by rewrite /observer /= Hout. }
    iEval (rewrite borrowed Hrun) in "H". iDestruct "H" as "(Hx & Hy & Hw)".
    iMod (again n msg y after Hplain with "Hy Hw") as "(%Hagain & Hy & Hz & Hw & Hslots)".
    iModIntro. iExists y,after. iFrame. iSplit; first by iPureIntro; rewrite borrowed Hrun; repeat split.
    by iEval (rewrite Hkept) in "Hslots".
  Qed.
End Cases.
