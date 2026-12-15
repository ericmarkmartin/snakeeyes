From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Search.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Search.
From SnakeEyes.CAPI Require Import Binary Scalar Keyed.

Definition search_type op :=
  match op with Contains => i32 | Count | FirstIndex => ssize_t end.

Section Search.
  Context `{!refinedcG Σ}.
  Context {World Object Cursor Exception : Type}.
  Variable model : search_model World Object Cursor Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition search_post op p q seq needle w v : iProp Σ :=
    (receiver p seq ∗ receiver q needle ∗ ∃ out after,
      ⌜search_call (max_int ssize_t) model op seq needle w out after⌝ ∗
      let '(r, err) := encode_result id (-1) out in
      ⌜val_to_Z v (search_type op) = Some r⌝ ∗ runtime after err)%I.

  Definition search_spec op (api : loc) : iProp Σ :=
    (□ ∀ p q seq needle w, receiver p seq -∗ receiver q needle -∗ runtime w None -∗
       WP call_pair api p q {{ search_post op p q seq needle w }})%I.

  Let maximum := max_int ssize_t.

  Definition search_entry op api : binding Σ (loc * loc) (api_result Z Exception) :=
    scalar_binding (search_type op) id (-1) (key_expr api).

  Theorem search_spec_equiv op api :
    search_spec op api ⊣⊢
    Iris.Search.search_spec maximum model runtime receiver op (search_entry op api).
  Proof.
    unfold search_entry. iSplit.
    - iIntros "#H !>" (p q x k w _) "Hp Hq Hw".
      rewrite -scalar_resources_equiv. iApply (wp_wand with "(H Hp Hq Hw)").
      iIntros (v) "($ & $ & $)".
    - iIntros "#H !>" (p q x k w) "Hp Hq Hw".
      iPoseProof ("H" with "[//] Hp Hq Hw") as "Hcall".
      iEval (rewrite -scalar_resources_equiv) in "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma wp_search_result op api p q seq needle w :
    search_spec op api -∗ receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p seq ∗ receiver q needle ∗ ∃ r err after,
      ⌜val_to_Z v (search_type op) = Some r⌝ ∗
      ⌜(search_bound (max_int ssize_t) op r /\ err = None) \/
        (r = -1 /\ exists e, err = Some e)⌝ ∗ runtime after err }}.
  Proof.
    rewrite search_spec_equiv. iIntros "Hapi Hp Hq Hw".
    have Hmax : 0 <= maximum by done.
    iPoseProof (Iris.Search.run_search_result maximum model runtime receiver op
      (search_entry op api) p q seq needle w Hmax with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv after Hbound) "($ & $ & Hw)".
    destruct out as [r|e].
    - iExists r, None, after. iFrame. by auto.
    - iExists (-1), (Some e), after. iFrame. iPureIntro. eauto.
  Qed.

  Definition count_post p q seq needle w v : iProp Σ :=
    (∃ out, ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      Iris.Search.count_post maximum model runtime receiver p q seq needle w out)%I.

  Lemma wp_count_if_present_calls test count p q seq needle w :
    search_spec Contains test -∗ search_spec Count count -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair test p q {{ v, ∃ k, ⌜val_to_Z v i32 = Some k⌝ ∗
      ((⌜k = 0 ∨ k = -1⌝ ∗ (∀ r, ⌜val_to_Z r ssize_t = Some k⌝ -∗
          count_post p q seq needle w r)) ∨
       (⌜k = 1⌝ ∗ WP call_pair count p q {{ count_post p q seq needle w }})) }}.
  Proof.
    rewrite !search_spec_equiv. iIntros "Htest Hcount Hp Hq Hw".
    have Hmax : 0 <= maximum by done.
    iPoseProof (Iris.Search.run_count_if_present maximum model runtime receiver
      (search_entry Contains test) (search_entry Count count) p q seq needle w Hmax
      with "Htest Hcount Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv) "H".
    iDestruct "H" as "[[%Hend H]|[-> H]]".
    - destruct Hend as [-> | [e ->]].
      + iExists 0. iSplit; first done. iLeft. iSplit; first by iPureIntro; left.
        iIntros (r Hr). iExists (Returned 0). by iFrame.
      + iExists (-1). iSplit; first done. iLeft. iSplit; first by iPureIntro; right.
        iIntros (r Hr). iExists (Raised e). by iFrame.
    - iExists 1. iSplit; first done. iRight. by iFrame.
  Qed.
End Search.
