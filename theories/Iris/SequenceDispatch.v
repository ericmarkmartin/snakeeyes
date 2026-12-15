From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction Operators Sequence
  SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Contract Effects Sequence.

Section Products.
  Context {Σ : gFunctors} `{Countable Id} {E Handle Index : Type}.
  Variable effects : sequence_effects Id E.
  Variable limit : Z.
  Variable empty_tuple : Id.
  Variable other : sequence_ops (sequence_world Id) Id E.
  Variable runtime : sequence_world Id -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Variable index : Index -> Z -> Prop.
  Local Notation ops := (product_ops effects limit empty_tuple other).

  Lemma run_tuple_once how entry p i x w items :
    index i 1%Z -> exact_values effects w TuplePayload x items ->
    Sequence.repeat_spec runtime receiver index ops how entry -∗ receiver p x -∗ runtime w None -∗
    run entry (p,i) (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hi Hx) "#H Hp Hw".
    iPoseProof ("H" $! p i x w 1%Z with "[//] Hp Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hcall) "[Hp Hw]".
    apply (tuple_once effects limit empty_tuple other _ _ _ _ _ _ Hx) in Hcall as [-> ->].
    by iFrame.
  Qed.

  Lemma run_tuple_left_empty how entry p q x y w items :
    exact_values effects w TuplePayload x [] -> exact_values effects w TuplePayload y items ->
    concat_spec runtime receiver ops how entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    run entry (p,q) (λ out, ⌜out = Returned y⌝ ∗ receiver p x ∗ receiver q y ∗ runtime w None)%I.
  Proof.
    iIntros (Hx Hy) "#H Hp Hq Hw".
    iApply (run_wand with "(H [//] Hp Hq Hw)"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hcall) "[Hargs Hw]".
    apply (tuple_concat_left_empty effects limit empty_tuple other _ _ _ _ _ _ _ Hx Hy)
      in Hcall as [-> ->]. iDestruct "Hargs" as "[$ $]". by iFrame.
  Qed.

  Lemma run_repeat_clear entry p i x w header items n :
    index i n -> (n <= 0)%Z -> payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    Sequence.repeat_spec runtime receiver index ops InPlace entry -∗
    receiver p x -∗ runtime w None -∗
    run entry (p,i) (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ ∃ after,
      ⌜drain_items effects (rev items) (put_payload w x header (Published ListPayload [])) after⌝ ∗
      runtime after None)%I.
  Proof.
    iIntros (Hi Hn Hrow Hcls) "#H Hp Hw".
    iPoseProof ("H" $! p i x w n with "[//] Hp Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hcall) "[Hp Hw]".
    apply (repeat_clear effects limit empty_tuple other _ _ _ _ _ _ _ Hn Hrow Hcls)
      in Hcall as [-> Hdrop]. iFrame "Hp". iSplit; first done. iExists after. by iFrame.
  Qed.

  Lemma run_list_overflow entry p i x w items n :
    index i n -> exact_values effects w ListPayload x items ->
    (limit < Z.max n 0 * Z.of_nat (length items))%Z ->
    Sequence.repeat_spec runtime receiver index ops Ordinary entry -∗
    receiver p x -∗ runtime w None -∗
    run entry (p,i) (λ out, receiver p x ∗ ∃ e after,
      ⌜out = Raised e /\ on_build_error effects AllocationFailed w e after⌝ ∗
      runtime after (Some e))%I.
  Proof.
    iIntros (Hi Hx Hlarge) "#H Hp Hw".
    iPoseProof ("H" $! p i x w n with "[//] Hp Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hcall) "[$ Hw]".
    destruct (exact_identifies _ _ _ _ _ Hx) as [Hfamily Hstored].
    apply (overflow_product effects limit empty_tuple other w ListPayload Ordinary x
      (RepeatBy n) (repeat_items n items) out after) in Hcall; [|done| |done|by rewrite repeat_size].
    - destruct Hcall as (e & -> & Herror). iExists e, after. by iFrame.
    - by exists items.
  Qed.
End Products.
