From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text Codecs StringMutation.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Indexed Text StringMutation.
From SnakeEyes.Examples.StringMutation Require Import Prefix Fill.

Local Open Scope Z_scope.

Section Api.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.
  Let handle := storage_ref owned building Characters.
  Let strings_model := strings (codecs model).

  Definition filling p x old ch w i :=
    (∃ mid, ⌜filled model x old ch w i mid ∧
       storage_view model Characters mid x (fill_prefix old i ch)⌝ ∗
       handle p x (fill_prefix old i ch) ∗ runtime mid None)%I.

  Definition fill_result p x old ch index w v :=
    ((∃ i mid err after,
       ⌜0 ≤ i < Z.of_nat (length old) ∧ filled model x old ch w i mid ∧
          write model x (fill_prefix old i ch) i ch mid
            (fill_prefix old i ch) (Raised err) after ∧ val_to_Z v u32 = Some (max_int u32)⌝ ∗
       handle p x (fill_prefix old i ch) ∗ runtime after (Some err)) ∨
     (∃ mid out after,
       ⌜filled model x old ch w (Z.of_nat (length old)) mid ∧
          string_view strings_model mid x (replicate (length old) ch) ∧
          read_char strings_model (replicate (length old) ch) index mid out after ∧
          val_to_Z v u32 = Some (encode_result id (max_int u32) out).1⌝ ∗
       owned p x ∗ runtime after (pending_error out)))%I.

  Lemma fill_from_write api p cv x old ch index w :
    code_value cv ch ->
    write_api model runtime owned building api -∗
    fill_step api p cv (Z.of_nat (length old)) (filling p x old ch w)
      (fill_result p x old ch index w).
  Proof.
    iIntros (Hch) "#Hwrite !>". iIntros (i iv Hi Hv) "HI".
    iDestruct "HI" as (mid [Hsteps Hview]) "[Hp Hw]".
    iPoseProof ("Hwrite" $! p iv cv x (fill_prefix old i ch) i ch mid
      with "[//] [//] [//] Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hout".
    iDestruct "Hout" as (out Hr data after Hwrite) "[Hp Hw]".
    destruct out as [[]|err].
    - have [Hdata _] := written model _ _ _ _ _ _ _ Hwrite.
      rewrite (fill_advance _ _ _ (proj1 Hi)) in Hdata. subst data.
      iLeft. iSplit; first done. iExists after. iFrame. iPureIntro.
      split; last exact (proj1 Hwrite). by econstructor.
    - have Hdata : data = fill_prefix old i ch.
      { destruct Hwrite as [_ H].
        destruct (write_error _ _ _ _ _ _) in H; [exact (proj2 H)|by destruct H]. }
      subst data. iRight. iSplit; first done. iLeft.
      iExists i, mid, err, after. by iFrame.
  Qed.

  Lemma read_filled api p jv x old ch index w :
    val_to_Z jv i64 = Some index ->
    read_spec strings_model runtime owned api -∗
    filling p x old ch w (Z.of_nat (length old)) -∗
    WP call_index api p jv {{ fill_result p x old ch index w }}.
  Proof.
    iIntros (Hj) "#Hread HI". iDestruct "HI" as (mid [Hsteps [_ Hview]]) "[Hp Hw]".
    have Htext := Hview _ (fill_done old ch).
    iEval (rewrite fill_done /handle initialized) in "Hp".
    iPoseProof ("Hread" $! p jv x (replicate (length old) ch) index mid
      with "[//] [$Hp] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hout".
    iDestruct "Hout" as (out Hv after Hread) "[Hp Hw]".
    iRight. iExists mid, out, after. by iFrame.
  Qed.

  (* A stable representation and an exclusive, unhashed receiver are
     one way to establish this premise. It need only hold in worlds
     reachable by successful iterations of this loop. *)
  Definition permitted x old ch w :=
    ∀ i mid, 0 ≤ i < Z.of_nat (length old) -> filled model x old ch w i mid ->
      write_error model mid x (fill_prefix old i ch) i ch = None.

  Lemma fill_success p x old ch index w v :
    0 ≤ index < Z.of_nat (length old) -> permitted x old ch w ->
    fill_result p x old ch index w v -∗
    ∃ after, ⌜filled model x old ch w (Z.of_nat (length old)) after ∧
               string_view strings_model after x (replicate (length old) ch) ∧
               val_to_Z v u32 = Some ch⌝ ∗ owned p x ∗ runtime after None.
  Proof.
    iIntros (Hindex Hok) "[Hfail|Hsuccess]".
    - iDestruct "Hfail" as (i mid err after [Hi [Hsteps [[_ Hwrite] _]]]) "_".
      rewrite (Hok _ _ Hi Hsteps) in Hwrite. by destruct Hwrite.
    - iDestruct "Hsuccess" as (mid out after [Hsteps [Htext [Hread Hv]]]) "[Hp Hw]".
      rewrite /read_char (fill_lookup _ _ _ Hindex) in Hread.
      destruct Hread as [-> ->]. iExists mid. by iFrame.
  Qed.
End Api.
