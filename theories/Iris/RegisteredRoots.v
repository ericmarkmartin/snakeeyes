From Stdlib Require Import Lia.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership CountedGraph CountedTransition
  OperatorPhase RegisteredReply.

Section Ledger.
  Context `{Countable Id}.
  Implicit Types (rs : gmultiset Id) (err item : option Id).

  Lemma register_indicator rs err item :
    with_indicator (register rs item) err = register (with_indicator rs err) item.
  Proof. destruct err,item; simpl; multiset_solver. Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Variable h : object_heap Id.
  Local Notation held := (accepted_ref (root γ)).

  (* The indicator's own root is unavailable to a stealing call.
     When the identities coincide, the supplied occurrence must be a
     second one. This gives membership in the ordinary ledger alone. *)
  Lemma ordinary rs err x :
    object_store γ h (with_indicator rs err) -∗ held err -∗ root γ x -∗ ⌜x ∈ rs⌝.
  Proof.
    iIntros "Hs Herr Hx". destruct err as [e|].
    - destruct (decide (x = e)) as [->|Hne].
      + iDestruct (aliases_count with "Hs Herr Hx") as %Hcount.
        iPureIntro. rewrite /with_indicator multiplicity_disj_union
          multiplicity_singleton_eq in Hcount. rewrite elem_of_multiplicity. lia.
      + iDestruct (root_present with "Hs Hx") as %Hx.
        iPureIntro. rewrite /with_indicator gmultiset_elem_of_disj_union
          gmultiset_elem_of_singleton in Hx. tauto.
    - by iApply (root_present with "Hs Hx").
  Qed.

  Lemma decompose rs err item :
    object_store γ h (with_indicator rs err) -∗ held err -∗ held item -∗
    ⌜rs = register (without_root rs item) item⌝.
  Proof.
    iIntros "Hs He Hx". destruct item as [x|]; last done.
    iDestruct (ordinary with "Hs He Hx") as %Hx.
    iPureIntro. simpl. multiset_solver.
  Qed.

  Context {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.

  Lemma registered_extra w rs err item :
    registered γ h η (w,rs) err -∗ held item -∗
    ⌜rs = register (without_root rs item) item⌝.
  Proof. iIntros "(Hs & _ & He) Hx". by iApply (decompose with "Hs He Hx"). Qed.
End Ledger.
