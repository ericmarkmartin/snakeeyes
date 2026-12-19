From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects ContextActions ContextCases
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership Collection.
Require SnakeEyes.Iris.ArgumentDisposal.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable ExceptionFields.
Require SnakeEyes.CAPI.ExceptionSlot.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof Counted.

Section Disposed.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable machine : object_heap nat -> frame nat -> gmultiset nat -> iProp Σ.
  Variable physical_ref : nat -> iProp Σ.
  Local Notation ptr := (address tab).
  Local Notation owned := (ExceptionSlot.owned γ tab physical_ref).
  Local Notation ref x := (owned (ptr x) x).
  Local Notation recv := (ref src).
  Local Notation input := (ref target).
  Local Notation out := (Counted.output γ tab physical_ref).
  Local Notation storage := (Counted.state γ η machine).
  Local Notation read := (Counted.read γ η tab machine physical_ref).
  Local Notation write := (Counted.write γ η tab machine physical_ref).
  Local Notation receipt := (retired γ old ∗ retired γ payload)%I.

  (* The old tuple and its payload are both logically retired before
     the late read. Its count table therefore contains neither record. *)
  Definition release api twice order :=
    (ref old -∗ storage (awaiting twice order) -∗
      WP call_ptr api (ptr old) {{ _,retired γ old ∗ retired γ payload ∗
        storage (complete order) }})%I.

  Lemma release_service drop twice order :
    release drop twice order -∗
    Iris.ArgumentDisposal.release out storage receipt (drop_entry drop) twice order.
  Proof.
    iIntros "Hdrop" (v) "[-> Hx] Hw".
    iApply (wp_wand with "(Hdrop Hx Hw)"). by iIntros (_) "($ & $ & $)".
  Qed.

  Theorem wp_disposed order twice client get set drop :
    fntbl_entry client (implementation order get set drop) -∗
    read get (initial twice) -∗ write set twice -∗
    read get (second twice order) -∗ release drop twice order -∗
    recv -∗ input -∗ storage (initial twice) -∗
    WP call_pair client (ptr src) (ptr target) {{ v,
      recv ∗ input ∗ out (answer order) v ∗ retired γ old ∗ retired γ payload ∗
      storage (issued_live order) }}.
  Proof.
    iIntros "Hclient Hfirst Hset Hsecond Hdrop Hr Ht Hw".
    iPoseProof (Iris.ArgumentDisposal.execute (ptr src) (ptr target) valid
      recv input out storage receipt (getter_entry get) (put_entry set)
      (drop_entry drop) twice order with "[Hfirst] Hset [Hsecond] [Hdrop] Hr Ht Hw") as "H".
    - by iApply (read_service with "Hfirst").
    - by iApply (read_service with "Hsecond").
    - by iApply (release_service with "Hdrop").
    - iPoseProof (wp_body order client get set drop (ptr src) (ptr target)
        (λ v,(recv ∗ input ∗ out (answer order) v ∗ receipt ∗ storage (issued_live order))%I)
        with "Hclient H") as "H".
      iApply (wp_wand with "H"). by iIntros (v) "($ & $ & $ & [$ $] & $)".
  Qed.
End Disposed.
