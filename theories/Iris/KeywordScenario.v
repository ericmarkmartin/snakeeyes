From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage GraphCursor GraphKeywords.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  Loan GraphReplies DictionaryState DictWalk GraphCursor KeywordScan.
From SnakeEyes.Runtime Require Import CheckGraph Number HashInteger DictStorageUpdate KeywordExample.
From SnakeEyes.Iris Require Import Reference DictionaryBootstrap GraphKeywords.
Require SnakeEyes.Iris.DictExample.

Lemma consistent_cells : dict_consistent initial.
Proof.
  apply update_dict_consistent; last done.
  intros x h xs. simpl. by rewrite lookup_empty.
Qed.

Lemma consistent_arrays : consistent (sequence_part initial).
Proof. intros x h phase. simpl. by rewrite lookup_empty. Qed.

Section Scenario.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)}.
  Local Notation whole γ η κ δ := (runtime γ η κ δ 14 8 9).
  Local Notation test γ η κ δ := (perform γ η κ δ string_family 14 8 9).
  Local Notation change γ η κ δ :=
    (DictExample.perform γ η κ δ 14 8 (integer_hash domain64 0) 14 12).

  Lemma start :
    ⊢ |==> ∃ γ η κ δ,
      whole γ η κ δ initial None ∗ root γ 14 ∗ root γ 14 ∗ root γ 12.
  Proof.
    iMod (bootstrap_runtime initial 14 8 header cells [9;14;14;12] closed
      consistent_arrays consistent_cells eq_refl) as (γ η κ δ) "(Hw & Hi & Hx & Hy & Hk & _)".
    { rewrite /items_live -Forall_forall -check_roots_exact. vm_compute. reflexivity. }
    iModIntro. iExists γ,η,κ,δ. rewrite /runtime. by iFrame.
  Qed.

  (* A live dictionary initially passes with a Unicode subclass present.
     A non-string key is inserted and rejected. Taking the exception
     transfers it into an independent root. Deletion restores acceptance,
     and validating the key itself now uses the other reserve. *)
  Lemma reject_and_retry :
    ⊢ |==> ∃ γ η κ δ (a b c d : api_result unit nat),
      ⌜a = Returned tt /\ b = Raised 8 /\ c = Returned tt /\ d = Raised 9⌝ ∗
      whole γ η κ δ restored (Some 9) ∗ root γ 8 ∗ root γ 14 ∗ root γ 14 ∗ root γ 12.
  Proof.
    iMod start as (γ η κ δ) "(Hw & Hx & Hy & Hk)".
    iMod (test γ η κ δ 14 initial with "Hx Hw") as (a Ha) "(Hx & Hw & Hi)".
    change (a = Returned tt) in Ha. subst a.
    iMod (change γ η κ δ (Some 14) initial valid with "Hx Hk Hy Hw")
      as "(Hx & Hk & Hy & Hw)".
    iMod (test γ η κ δ 14 inserted with "Hx [$Hw $Hi]") as (b Hb) "(Hx & Hw & Hi)".
    change (b = Raised 8) in Hb. subst b.
    iPoseProof (graph_take_spec γ δ heap (extra γ η κ 14 8)) as "#Htake".
    iPoseProof ("Htake" $! inserted (Some 8) with "Hw") as "H".
    iMod (realize_take γ δ tt _ with "H") as (v) "[Href Hw]".
    iDestruct (reference_exact with "Href") as "[-> Herr]".
    iMod (change γ η κ δ None inserted (result_valid _ _ _ 12 (Some 14) valid)
      with "Hx Hk [] Hw") as "(Hx & Hk & _ & Hw)"; first done.
    iMod (test γ η κ δ 14 restored with "Hx [$Hw $Hi]") as (c Hc) "[Hx Hw]".
    change (c = Returned tt) in Hc. subst c.
    iMod (test γ η κ δ 12 restored with "Hk Hw") as (d Hd) "[Hk Hw]".
    change (d = Raised 9) in Hd. subst d.
    iModIntro. iExists γ,η,κ,δ,(Returned tt),(Raised 8),(Returned tt),(Raised 9).
    by iFrame.
  Qed.
End Scenario.
