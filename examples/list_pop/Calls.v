From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices Ssize Length ContainerSize.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Unary Array Slices Reference Status ContainerSize.
From SnakeEyes.Palladium Require Import ListPop.
From SnakeEyes.Examples.ListPop Require Import Operation Deletion.

Section Continuations.
  Context `{!refinedcG Σ}.
  Variable splice dec : loc.
  Variable p : loc.
  Variable Φ : val -> iProp Σ.

  Definition after_splice (q : loc) (v : val) : iProp Σ :=
    ((⌜val_to_Z v i32 = Some 0⌝ ∗ Φ (val_of_loc q)) ∨
     (⌜val_to_Z v i32 = Some (-1)⌝ ∗ WP call_ptr dec q {{ _, Φ (val_of_loc NULL_loc) }}))%I.

  Definition after_get (iv : val) (i : Z) (v : val) : iProp Σ :=
    (∃ q, ⌜val_to_loc v = Some q⌝ ∗ wp_if_precond q ∗
      ((⌜q = NULL_loc⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
       (⌜q.2 ≠ 0⌝ ∗ ⌜(i+1)%Z ∈ ssize_t⌝ ∗
        ∀ j, ⌜val_to_Z j ssize_t = Some (i+1)%Z⌝ -∗
          WP Call (Val splice) (Val <$> slice_set_args p iv j NULL_loc) {{ after_splice q }})))%I.

  Definition get_step (get : loc) (i : Z) : iProp Σ :=
    (∀ iv, ⌜val_to_Z iv ssize_t = Some i⌝ -∗
      WP call_index get p iv {{ after_get iv i }})%I.

  Definition pop_steps (get size : loc) (count : nat) (n : Z) : iProp Σ :=
    let read := get_step get (pop_index count n) in
    if decide (n < 0)%Z then
      (WP call_ptr size p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat count)⌝ ∗ read }})%I
    else read.
End Continuations.

(* The client reads a single normalized index. A binding can supply
   just that call, even if its unsigned guard needs a range premise. *)
Section Position.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable row : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition read_position get i : iProp Σ :=
    (∀ p iv items x w, ⌜val_to_Z iv ssize_t = Some i⌝ -∗
      ⌜contents row ListPayload w x = Some items⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_index get p iv {{ array_read_post row runtime receiver owned live address
        ListStrong p items x w i }})%I.

  Lemma specialize_read get i :
    array_read_spec row runtime receiver owned live address ListStrong get -∗
    read_position get i.
  Proof. iIntros "#H" (p iv items x w). by iApply "H". Qed.
End Position.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : slice_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition pop_post p x w i v : iProp Σ :=
    (receiver p x ∗ object_post runtime owned (pop_effect model release x i w) v)%I.

  (* Both general reads and a generated hit-only read use this
     continuation. A failed splice still owns the fetched reference
     until the rollback release returns under the pending error. *)
  Lemma remove_fetched splice dec p x items i w y iv v :
    contents (arrays model) ListPayload w x = Some items ->
    (Z.of_nat (length items) ≤ max_int ssize_t)%Z ->
    at_index items i = Some y -> val_to_Z iv ssize_t = Some i ->
    delete_one model runtime receiver splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ optional_ref owned (Some y) v -∗
    runtime w None -∗ after_get splice dec p (pop_post p x w i) iv i v.
  Proof.
    iIntros (Hitems Hbound Hhit Hiv) "#Hsplice #Hdec #Htestable Hp Href Hw".
    iDestruct "Href" as (q [Hq Hnz]) "Hy".
    iDestruct ("Htestable" with "Hy") as "[Htest Hy]".
    iExists q. iFrame "Htest". iSplit; first done. iRight. iSplit; first done.
    iSplit.
    { iPureIntro. have [Hpos Hnext] := hit_has_successor _ _ _ Hhit.
      have Hmin : (min_int ssize_t ≤ 0)%Z by done. split; lia. }
    iIntros (j Hj).
    iPoseProof ("Hsplice" $! p iv j x items i y w
      with "[//] [//] [//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "[Hp H]".
    iDestruct "H" as (action mid Hdelete) "H". destruct action as [[]|e];
      iDestruct "H" as "[%Hz Hw]".
    + iLeft. iSplit; first done. iFrame "Hp". iExists (Returned y), mid.
      iSplit; first by iPureIntro; eapply deleted; eassumption.
      rewrite /new_ref_result /=. iFrame "Hw". iExists q. iFrame. iPureIntro.
      split; [apply val_to_of_loc|done].
    + iRight. iSplit; first done.
      iPoseProof ("Hdec" $! (val_of_loc q) (Some y) mid (Some e) with "[Hy] Hw") as "H".
      { iExists q. iFrame. iPureIntro. split; [apply val_to_of_loc|done]. }
      iApply (wp_wand with "H"). iIntros (u) "H". iDestruct "H" as (final Hdrop) "Hw".
      iFrame "Hp". iExists (Raised e), final. iSplit; first by iPureIntro; eapply rolled_back; eassumption.
      rewrite /new_ref_result /=. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.

  Lemma get_and_remove_at get splice dec p x items i w :
    contents (arrays model) ListPayload w x = Some items ->
    (Z.of_nat (length items) ≤ max_int ssize_t)%Z ->
    read_position (arrays model) runtime receiver owned live address get i -∗
    delete_one model runtime receiver splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    get_step splice dec p (pop_post p x w i) get i.
  Proof.
    iIntros (Hitems Hbound) "Hget #Hsplice #Hdec #Htestable Hp Hw".
    iIntros (iv Hiv).
    iPoseProof ("Hget" $! p iv items x w with "[//] [//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hp & H)".
    iDestruct "H" as (out after Hstep) "H". destruct out as [y|e].
    - inversion Hstep as [y' Hhit|]; subst after.
      iDestruct "H" as "(_ & Href & Hw)".
      by iApply (remove_fetched _ _ _ _ _ _ _ _ _ _ Hitems Hbound Hhit Hiv
        with "Hsplice Hdec Htestable Hp Href Hw").
    - iDestruct "H" as "(_ & %Hnull & Hw)".
      iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iFrame "Hp". iExists (Raised e), after.
      iSplit; first by iPureIntro; eapply invalid_position; eassumption.
      rewrite /new_ref_result /=. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.

  Lemma get_and_remove get splice dec p x items i w :
    contents (arrays model) ListPayload w x = Some items ->
    (Z.of_nat (length items) ≤ max_int ssize_t)%Z ->
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    get_step splice dec p (pop_post p x w i) get i.
  Proof.
    iIntros (Hitems Hbound) "Hget Hsplice".
    iApply (get_and_remove_at get splice dec p x items i w Hitems Hbound with "[Hget] [Hsplice]").
    - by iApply specialize_read.
    - by iApply delete_from_slice.
  Qed.

  Variable view : container_view W O (max_int ssize_t).

  (* The same normalization prefix serves both a general call and a
     known miss that needs no deletion or release capability. *)
  Lemma size_then_get get splice size dec p x n w count len Φ :
    view ListItems w x = Some len -> length_Z len = Z.of_nat count ->
    container_size_spec view runtime receiver ListItems size -∗
    (receiver p x -∗ runtime w None -∗ get_step splice dec p Φ get (pop_index count n)) -∗
    receiver p x -∗ runtime w None -∗ pop_steps splice dec p Φ get size count n.
  Proof.
    iIntros (Hview Hlen) "#Hsize Hrun Hp Hw".
    rewrite /pop_steps. case_decide; last by iApply ("Hrun" with "Hp Hw").
    iPoseProof ("Hsize" $! p x w len with "[//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hp & Hw)".
    iSplit; first by rewrite -Hlen. by iApply ("Hrun" with "Hp Hw").
  Qed.

  Lemma collect_calls_at get splice size dec p x items n w len :
    contents (arrays model) ListPayload w x = Some items ->
    view ListItems w x = Some len -> length_Z len = Z.of_nat (length items) ->
    container_size_spec view runtime receiver ListItems size -∗
    read_position (arrays model) runtime receiver owned live address get (pop_index (length items) n) -∗
    delete_one model runtime receiver splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    pop_steps splice dec p (pop_post p x w (pop_index (length items) n)) get size (length items) n.
  Proof.
    iIntros (Hitems Hview Hlen) "#Hsize Hget Hsplice Hdec Htestable Hp Hw".
    have Hmax : (Z.of_nat (length items) ≤ max_int ssize_t)%Z.
    { rewrite -Hlen. exact (proj2 (ssize_range (length_ssize len))). }
    iPoseProof (get_and_remove_at get splice dec p x items (pop_index (length items) n) w
      Hitems Hmax with "Hget Hsplice Hdec Htestable") as "Hrun".
    by iApply (size_then_get get splice size dec p x n w _ _ _ Hview Hlen
      with "Hsize Hrun Hp Hw").
  Qed.

  Lemma collect_calls get splice size dec p x items n w len :
    contents (arrays model) ListPayload w x = Some items ->
    view ListItems w x = Some len -> length_Z len = Z.of_nat (length items) ->
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    pop_steps splice dec p (pop_post p x w (pop_index (length items) n)) get size (length items) n.
  Proof.
    iIntros (Hitems Hview Hlen) "Hsize Hget Hsplice".
    iApply (collect_calls_at get splice size dec p x items n w len Hitems Hview Hlen
      with "Hsize [Hget] [Hsplice]").
    - by iApply specialize_read.
    - by iApply delete_from_slice.
  Qed.
End API.
