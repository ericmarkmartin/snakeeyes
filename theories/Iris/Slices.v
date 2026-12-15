From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices.
From SnakeEyes.Iris Require Import Contract Effects.

Section Slices.
  Context {W O E : Type}.
  Variable model : slice_model W O E.

  Lemma whole_tuple x xs w i j out after :
    contents (arrays model) TuplePayload w x = Some xs ->
    exact_tuple model w x = true -> (i <= 0)%Z -> (Z.of_nat (length xs) <= j)%Z ->
    slice_get model (PayloadSlice TuplePayload) x i j w out after ->
    out = Returned x ∧ after = w.
  Proof.
    intros Hxs Hexact Hi Hj [ys [Hys Hslice]]. rewrite Hxs in Hys. inversion Hys; subst.
    apply Z.leb_le in Hi. apply Z.leb_le in Hj.
    by rewrite Hexact Hi Hj in Hslice.
  Qed.

  (* This says how many elements were installed before retiring the old
     segment. Both iterable conversion and retirement can run callbacks. *)
  Definition replacement x start stop input w after :=
    ∃ ys mid xs installed,
      prepare_items model x input w (Returned ys) mid ∧
      contents (arrays model) ListPayload mid x = Some xs ∧
      committed (arrays model) x mid (splice xs start stop ys) installed ∧
      length (splice xs start stop ys) + length (segment xs start stop) = length xs + length ys ∧
      cleanup model (segment xs start stop) installed after.

  Lemma replacement_spec x i j input w after :
    list_splice model x i j input w (Returned tt) after ↔ replacement x i j input w after.
  Proof.
    split.
    - intros H. inversion H as [| |ys mid xs installed last Hprepare Hxs Hcommit Hdrop]; subst.
      exists ys, mid, xs, installed. split; first done. split; first done.
      split; first done. split; [apply splice_length|done].
    - intros (ys & mid & xs & installed & Hprepare & Hxs & Hcommit & _ & Hdrop).
      by eapply Spliced; eauto.
  Qed.

  Context {Σ : gFunctors} {H I : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable input : H -> option O -> iProp Σ.
  Variable index : I -> Z -> Prop.

  Definition new_spec (entry : binding Σ (H * H * H) (api_result O E)) : iProp Σ :=
    (□ ∀ p q r x y z w, input p x -∗ input q y -∗ input r z -∗ runtime w None -∗
      run_effect runtime entry (p,q,r) (create model x y z) w
        (λ _ _, input p x ∗ input q y ∗ input r z))%I.

  Definition get_spec kind (entry : binding Σ (H * I * I) (api_result O E)) : iProp Σ :=
    (□ ∀ p i j x start stop w, ⌜index i start⌝ -∗ ⌜index j stop⌝ -∗
      ⌜allowed model kind w x⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry (p,i,j) (slice_get model kind x start stop) w
        (λ _ _, receiver p x))%I.

  Definition delete_spec (entry : binding Σ (H * I * I) (api_result unit E)) : iProp Σ :=
    (□ ∀ p i j x start stop w, ⌜index i start⌝ -∗ ⌜index j stop⌝ -∗
      receiver p x -∗ runtime w None -∗
      run_effect runtime entry (p,i,j) (assign_slice model x start stop None) w
        (λ _ _, receiver p x))%I.

  Definition set_spec (concrete : bool)
      (entry : binding Σ (H * I * I * H) (api_result unit E)) : iProp Σ :=
    let action := if concrete then list_splice model else assign_slice model in
    (□ ∀ p i j q x start stop y w, ⌜index i start⌝ -∗ ⌜index j stop⌝ -∗
      ⌜concrete = true -> typed model ListPayload w x⌝ -∗
      receiver p x -∗ input q y -∗ runtime w None -∗
      run_effect runtime entry (p,i,j,q) (action x start stop y) w
        (λ _ _, input q y ∗ receiver p x))%I.

  Lemma run_whole_tuple entry p i j x start stop w xs :
    index i start -> index j stop ->
    contents (arrays model) TuplePayload w x = Some xs -> exact_tuple model w x = true ->
    (start <= 0)%Z -> (Z.of_nat (length xs) <= stop)%Z ->
    get_spec (PayloadSlice TuplePayload) entry -∗ receiver p x -∗ runtime w None -∗
    run entry (p,i,j) (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hi Hj Hxs Hexact Hlo Hhi) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! p i j x start stop w with "[//] [//] [] Hp Hw") as "H";
      first by iPureIntro; exists xs.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[Hp Hw]".
    destruct (whole_tuple x xs w start stop out after Hxs Hexact Hlo Hhi Hout) as [-> ->].
    by iFrame.
  Qed.

  Definition splice_result x start stop y w (out : api_result unit E) after :=
    match out with
    | Returned _ => replacement x start stop y w after
    | Raised e => list_splice model x start stop y w (Raised e) after
    end.

  Lemma run_splice entry p i j q x start stop y w :
    index i start -> index j stop -> typed model ListPayload w x ->
    set_spec true entry -∗ receiver p x -∗ input q y -∗ runtime w None -∗
    run_effect runtime entry (p,i,j,q) (splice_result x start stop y) w
      (λ _ _, input q y ∗ receiver p x)%I.
  Proof.
    iIntros (Hi Hj Hlist) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p i j q x start stop y w with "[//] [//] [//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "H". iExists after. iFrame.
    iPureIntro. destruct out as [[]|e]; last done. by apply replacement_spec.
  Qed.
End Slices.
