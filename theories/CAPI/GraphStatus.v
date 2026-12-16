From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup OptionalStatus.
From SnakeEyes.Iris Require Import Contract Ownership OptionalStatus CountedGraph GraphStatus.
From SnakeEyes.CAPI Require Import Reference Binding OptionalObject HandleTable HandleDrop
  RootPointer OptionalStatus CountedProbe.

Section Service.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table Id.
  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation owns := (at_pointer tab (testable γ tab)).
  Local Notation state := (counted_state γ ρ heap extra).
  Local Notation keep := (λ _ : Id, λ w after : W, after = w).
  Local Notation result := (api_result (option Id) Id).

  Definition probe_when fn (out : result) :=
    match out with Returned (Some _) => emp%I | _ => probes γ ρ tab fn end.

  Lemma owned_testable : ⊢ test_objects owns.
  Proof.
    iPoseProof (testable_loan γ tab) as "#Hloan".
    iIntros "!>" (p x) "Hp".
    iDestruct ("Hloan" with "Hp") as "($ & Hx & Hk)". by iApply "Hk".
  Qed.

  Lemma status_service release probe rs out :
    drops γ tab release -∗ probe_when probe out -∗
    service pointer_test (drop_call release) (indicator_entry probe)
      (account γ ρ heap extra rs) pointer_value owns keep out.
  Proof.
    iIntros "#Hrelease Hprobe".
    destruct out as [[x|]|e]; [|by iApply (counted_branch with "Hprobe")..].
    iIntros (v w) "Hv Hw".
    iDestruct "Hv" as (p [Hv _]) "[-> [Hx _]]".
    iApply ("Hrelease" $! v (Some x) _ with "[//]").
    iApply (counted_drop γ ρ heap extra w rs None x _ with "Hx Hw").
    iIntros "Hw". iExists w. by iFrame.
  Qed.

  Lemma classify release probe w rs (out : result) v (Φ : val -> iProp Σ) :
    drops γ tab release -∗ probe_when probe out -∗
    optional_ref owns (encode_result id None out).1 v -∗
    state w (with_return id rs out) (pending out) -∗
    (state w rs (pending out) -∗ Φ (i2v (optional_status out) i32)) -∗
    status_steps release probe Φ v.
  Proof.
    iIntros "Hdrop Hprobe Hv Hw Hk".
    iEval (rewrite optional_ref_equiv) in "Hv".
    iPoseProof (run_classifier pointer_test pointer_test (drop_call release)
      (indicator_entry probe) (account γ ρ heap extra rs) pointer_value owns keep w out v
      with "[] [Hdrop Hprobe] Hv [Hw]") as "H".
    - iApply test_strong. iApply owned_testable.
    - by iApply (status_service with "Hdrop Hprobe").
    - by destruct out.
    - iApply (run_wand with "H"). iIntros (z) "[-> H]".
      iDestruct "H" as (after Hafter) "Hw".
      apply preserve_result in Hafter. subst after. by iApply "Hk".
  Qed.
End Service.
