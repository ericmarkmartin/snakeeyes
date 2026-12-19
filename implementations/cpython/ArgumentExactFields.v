From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionFields ContextActions ContextCases
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Reference HandleTable.
Require SnakeEyes.CAPI.ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldCell ExceptionFieldPromote ExceptionArgsWrite
  ExactCounts ExactRoots ExceptionExactFields ArgumentDropPlan.
Require SnakeEyes.Examples.ArgumentSwap.Counted.

Section Access.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation ref := (λ _ : nat, emp%I).
  Local Notation current := (exact_state (W:=frame nat) γ η argument_outside argument_fixed ptr).

  (* Ownership of the block and its cache bucket changes only during
     the explicit release. Reads and protected assignments preserve it. *)
  Variable initial_storage released_storage : iProp Σ.

  Definition argument_storage (h : object_heap nat) :=
    if h !! old is Some (Some _) then initial_storage else released_storage.
  Definition argument_cell w := exception_cell (ptr src) Args (val_of_loc (ptr (argument w))).
  Definition argument_machine h w roots :=
    (exact_counts argument_outside argument_fixed ptr h roots ∗
      argument_cell w ∗ argument_storage h)%I.
  Local Notation machine := (Counted.state γ η argument_machine).

  Lemma expose_argument b :
    machine b ⊣⊢
      current (image b) (status b) (handles b) None ∗
      argument_cell (status b) ∗ argument_storage (image b).
  Proof. iSplit; [iIntros "[$ ($ & $ & $)]"|iIntros "[[$ $] $]"]. Qed.

  Lemma read_argument api e b :
    accessible b -> exception_reads Args api e -∗
    Counted.read γ η tab argument_machine ref api b.
  Proof.
    iIntros ([Hlive Hroom]) "Hapi Hr Hw".
    iDestruct (expose_argument with "Hw") as "(Hw & Hcell & Hother)".
    iPoseProof (wp_exact_field γ η argument_outside argument_fixed tab api e (ptr src) Args
      (image b) (status b) (handles b) None (item b) Hlive Hroom
      with "Hapi Hcell Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(-> & Hcell & Hx & Hw)".
    iFrame "Hr". iSplitL "Hx".
    - iExists (ptr (item b)). iFrame "Hx". iPureIntro.
      repeat split; [apply val_to_of_loc|apply nonnull].
    - iApply (expose_argument (copy b)). by iFrame.
  Qed.

  Lemma write_argument api cast inc xdec dealloc twice :
    args_writes api cast inc xdec dealloc -∗
    Counted.write γ η tab argument_machine ref api twice.
  Proof.
    iIntros "Hapi Hr [_ [Hx _]] Hw".
    iDestruct (expose_argument with "Hw") as "(Hw & Hcell & Hother)".
    iPoseProof (wp_exact_set_args γ η argument_outside argument_fixed tab (live_site twice)
      slot api cast inc xdec dealloc original published (handles (held twice)) None target old
      eq_refl eq_refl (setting_room twice) (held_after_commit twice)
      with "Hapi Hcell Hx Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (_) "(Hcell & Hx & Hw)".
    iFrame "Hr". iSplitL "Hx"; first by iFrame.
    iApply (expose_argument (written twice)). by iFrame.
  Qed.
End Access.
