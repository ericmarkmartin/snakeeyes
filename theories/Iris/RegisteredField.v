From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Effects Loan Ownership StorageRead
  RegisteredReply Realization.

(* In a fixed pool the field can expose evidence of liveness without
   issuing an ordinary root. Promotion requires a separate transition. *)
Section Field.
  Context {S : Type} `{Countable Id}.
  Variable pool : object_heap Id.
  Local Notation W := (world S Id).
  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation issue := (λ d : Id,@ret S Id Id d).

  Definition borrow d : iProp Σ := ⌜live pool d⌝%I.
  Definition copy := answer γ pool η Some issue.

  Lemma promote :
    ⊢ loan_operation current borrow hold (observe Some issue (λ _,None)) copy.
  Proof.
    iIntros "!>" (d w) "%Hd Hw".
    iApply (run_effect_frame with "[]"); first done.
    by iApply (run_answer γ pool η Some issue (λ _,None) d w Hd with "Hw").
  Qed.

  Variable runtime : W -> option Id -> iProp Σ.
  Variable field : S -> Id -> option Id.
  Definition get := storage_read runtime (λ w,field w.1).

  Lemma read :
    (∀ s obj d,field s obj = Some d -> live pool d) ->
    ⊢ □ ∀ obj d w, ⌜field w.1 obj = Some d⌝ -∗ hold obj -∗ runtime w None -∗
      run get obj (λ x,⌜x = d⌝ ∗ borrow d ∗ (borrow d -∗ hold obj) ∗ runtime w None).
  Proof.
    intros Hlive. iIntros "!>" (obj d w Hd) "Hobj Hw".
    iApply (run_storage_read runtime (λ u,field u.1) w None obj d _ Hd with "Hw").
    iIntros "$". iSplit; first done. iSplit; last by iIntros "_".
    by iPureIntro; apply (Hlive _ _ _ Hd).
  Qed.
End Field.
