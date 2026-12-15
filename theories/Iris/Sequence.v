From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SequenceIndex Operators Sequence.
From SnakeEyes.Iris Require Import Contract Effects Keyed.

Section Sequence.
  Context {Σ : gFunctors} {W O E H I : Type} {m : Z}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.

  Definition indexed_spec {R} (action : O -> Z -> effect W R E)
      (entry : binding Σ (H * I) (api_result R E)) : iProp Σ :=
    (□ ∀ p i x w n, ⌜index i n⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry (p,i) (action x n) w (λ _ _, receiver p x))%I.

  Variable model : sequence_model W O E m.

  Definition get_spec := indexed_spec (λ x n w, sequence_read model x w n).
  Definition delete_spec := indexed_spec (λ x n w, sequence_write model None x w n).
  Definition set_spec (entry : binding Σ (H * I * H) (api_result unit E)) : iProp Σ :=
    (□ ∀ p i q x y w n, ⌜index i n⌝ -∗ receiver p x -∗ receiver q y -∗
      runtime w None -∗ run_effect runtime entry (p,i,q)
        (λ before, sequence_write model (Some y) x before n) w (λ _ _, receiver q y ∗ receiver p x))%I.

  (* The same rule handles direct indexing, a known length callback,
     and propagation of an exception from that callback. *)
  Lemma run_get_known entry p i x w n result mid :
    index i n -> has_action model Fetch w x = true -> known_adjustment model x w n result mid ->
    get_spec entry -∗ receiver p x -∗ runtime w None -∗
    run_effect runtime entry (p,i) (λ _, dispatch x (read_item model) result mid) w
      (λ _ _, receiver p x)%I.
  Proof.
    iIntros (Hi Hslot Hindex) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p i x w n with "[//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. exact (known_index model x w n (read_item model) Fetch result mid
      out after Hslot Hindex Hout).
  Qed.

  Lemma run_set_known entry p i q x y w n result mid :
    index i n -> has_action model Assign w x = true -> known_adjustment model x w n result mid ->
    set_spec entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    run_effect runtime entry (p,i,q) (λ _, dispatch x (write_item model (Some y)) result mid)
      w (λ _ _, receiver q y ∗ receiver p x)%I.
  Proof.
    iIntros (Hi Hslot Hindex) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p i q x y w n with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "H". iExists after. iFrame.
    iPureIntro. exact (known_index model x w n (write_item model (Some y)) Assign result mid
      out after Hslot Hindex Hout).
  Qed.

  Lemma run_delete_known entry p i x w n result mid :
    index i n -> has_action model Delete w x = true -> known_adjustment model x w n result mid ->
    delete_spec entry -∗ receiver p x -∗ runtime w None -∗
    run_effect runtime entry (p,i) (λ _, dispatch x (write_item model None) result mid)
      w (λ _ _, receiver p x)%I.
  Proof.
    iIntros (Hi Hslot Hindex) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p i x w n with "[//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. exact (known_index model x w n (write_item model None) Delete result mid
      out after Hslot Hindex Hout).
  Qed.

  Variable ops : sequence_ops W O E.
  Definition any {K} (_ : W) (_ : O) (_ : K) := True.
  Definition concat_spec how :=
    keyed_spec runtime receiver receiver any (λ x y, combine_sequence ops how x (ConcatWith y)).
  Definition repeat_spec how :=
    indexed_spec (λ x n, combine_sequence ops how x (RepeatBy n)).

  Context {P : Type}.
  Variable message : P -> list Z -> iProp Σ.
  Definition fast_spec := keyed_spec runtime receiver message any (fast ops).

  Lemma run_fast_exact entry p q x msg w :
    fast_input ops w x = true ->
    fast_spec entry -∗ receiver p x -∗ message q msg -∗ runtime w None -∗
    run entry (p,q) (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ message q msg ∗ runtime w None)%I.
  Proof.
    iIntros (Hexact) "Hapi Hp Hq Hw".
    iApply (run_keyed runtime receiver message any (fast ops) entry p q x msg w _ Logic.I
      with "Hapi Hp Hq Hw").
    iIntros (out after Hfast) "$ $ Hw". rewrite /fast Hexact in Hfast.
    destruct Hfast as [-> ->]. by iFrame.
  Qed.
End Sequence.
