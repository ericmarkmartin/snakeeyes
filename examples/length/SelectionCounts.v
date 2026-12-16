From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList Size.
From SnakeEyes.Palladium Require Import Select SelectReport.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment.
From SnakeEyes.Examples.Length Require Import SelectionDispatch.

Lemma selected_member {A} how (x y : A) b : selected_identity how x y b ∈ [y;x].
Proof. by destruct how, b; rewrite elem_of_cons list_elem_of_singleton; [left|right|right|left]. Qed.

Definition count_after (selected p : loc) n :=
  if decide (p = selected) then incremented n else n.

Section Counts.
  Context `{!refinedcG Σ}.
  Implicit Types (p q selected : loc).

  (* Equal handles describe a single count cell. The count is never
     split into two writable permissions, even for equal inputs. *)
  Definition operand_counts p q k l :=
    (low_count p k ∗ if decide (p = q) then ⌜k = l⌝ else low_count q l)%I.

  Definition promoted_counts p q k l selected :=
    operand_counts p q (count_after selected p k) (count_after selected q l).

  Lemma count_loan p q k l selected :
    0 < k -> 0 < l -> selected ∈ [q;p] ->
    operand_counts p q k l -∗
    ∃ n, ⌜0 < n⌝ ∗ low_count selected n ∗
      (low_count selected (incremented n) -∗ promoted_counts p q k l selected).
  Proof.
    intros Hk Hl. rewrite elem_of_cons list_elem_of_singleton.
    rewrite /promoted_counts /operand_counts /count_after. destruct (decide (p = q)) as [-> | Hne].
    - intros Hsame. have -> : selected = q by tauto. rewrite !decide_True //.
      iIntros "[Hk ->]". iExists l. iFrame "Hk". iSplit; first done. by iIntros "$".
    - intros [-> | ->].
      + rewrite decide_False; last done. rewrite decide_True //.
        iIntros "[Hk Hl]". iExists l. iFrame "Hl". iSplit; first done. by iIntros "$".
      + rewrite decide_True; last done. rewrite decide_False; last congruence.
        iIntros "[Hk Hl]". iExists k. iFrame "Hk". iSplit; first done. by iIntros "$".
  Qed.

  Lemma wp_promote_operand promote p q k l selected :
    0 < k -> 0 < l -> selected ∈ [q;p] ->
    promote_code promote -∗ operand_counts p q k l -∗
    WP call_ptr promote selected {{ v, ⌜v = val_of_loc selected⌝ ∗
      promoted_counts p q k l selected }}.
  Proof.
    iIntros (Hk Hl Hselected) "Hapi Hcounts".
    iDestruct (count_loan p q k l selected Hk Hl Hselected with "Hcounts") as (n Hn) "[Hn HK]".
    iPoseProof (wp_counted_choice _ _ _ Hn with "Hapi Hn") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hn]". by iApply "HK".
  Qed.

  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).

  Lemma retain_selected how (x y : Id) b w :
    core w None -∗ list_roots γ [y;x] ==∗
    core w None ∗ list_roots γ [y;x] ∗ root γ (selected_identity how x y b).
  Proof.
    iIntros "[Hg Hextra] Hroots". iDestruct "Hg" as (rs) "[Hs Hpending]".
    iMod (retain_list_member _ _ _ _ _ (selected_member how x y b) with "Hs Hroots")
      as "(Hs & Hroots & Hresult)".
    iModIntro. iFrame "Hextra Hroots Hresult". iExists _. by iFrame.
  Qed.
End Counts.
