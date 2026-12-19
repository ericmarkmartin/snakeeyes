From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge ExceptionFields.
From SnakeEyes.Iris Require Import Ownership CountedGraph RegisteredHeap RegisteredRoots.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable.
From SnakeEyes.CPython Require Import Retain DropContinuation ExceptionFieldCell ExceptionFieldPromote
  ExceptionFieldAssign ExceptionSlotRead ExceptionArgsWrite ExactCounts ExactCountUpdate
  ExactCountTransfer ExactRoots.

Section Fields.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).
  Local Notation cell p f x := (exception_cell p f (val_of_loc (ptr x))).

  Lemma wp_exact_field api e p f h w rs err x :
    live h x -> retainable outside fixed h (with_indicator rs err) x ->
    exception_reads f api e -∗ cell p f x -∗ current h w rs err -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc (ptr x)⌝ ∗ cell p f x ∗
      root γ x ∗ current h w (register rs (Some x)) err }}.
  Proof.
    iIntros (Hx Hroom) "Hread Hcell Hw".
    iApply (wp_exception_get_counted _ _ _ _ _ _ _ (val_to_of_loc (ptr x))
      with "Hread Hcell"). iIntros "Hcell".
    iApply (field_promotion tab f x). iApply (can_retain_mono with "[Hw]").
    { by iApply (exact_acquire _ _ _ _ _ _ _ _ _ _ Hx Hroom with "Hw"). }
    iIntros "H". by iFrame.
  Qed.

  Variable site : context_site Id.
  Variable slot : W -> option Id.
  Local Notation self := (ptr (owner site)).
  Local Notation row x := (cell self Args x).
  Local Notation graph w := (ContextEdge.heap site (slot w)).
  Local Notation state w := (current (graph w) w).

  (* Retain the borrowed input, publish the new pointer, then release
     the saved old tuple under the caller's independent root. *)
  Theorem wp_exact_set_args api cast inc xdec dealloc w t rs err x y :
    slot w = Some y -> slot t = Some x ->
    retainable outside fixed (graph w) (with_indicator rs err) x ->
    shared_after outside fixed (graph t) (with_indicator rs err) y ->
    args_writes api cast inc xdec dealloc -∗ row y -∗
    root γ x -∗ state w rs err -∗
    WP call_pair api self (ptr x) {{ _, row x ∗ root γ x ∗ state t rs err }}.
  Proof.
    iIntros (Hy Hx Hroom Hshared) "(Hfn & Hcast & Hinc & Hdec) Hcell Hx [Hw Hcounts]".
    iAssert (⌜live (graph w) x⌝)%I as %Hlive.
    { iDestruct "Hw" as "[_ [Hs _]]". by iApply (root_live with "Hs Hx"). }
    iApply (wp_exception_assignment (Some inc) _ _ _ _ _ _
      (ex_intro _ _ (val_to_of_loc (ptr x))) with "Hfn Hcast").
    rewrite /assignment_step.
    iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "[Hcounts]").
    { by iApply (exact_retain _ _ _ _ _ _ Hlive Hroom with "Hcounts"). }
    iIntros "Hcounts". iExists (val_of_loc (ptr y)). iFrame "Hcell". iIntros "Hcell".
    iMod (RegisteredHeap.publish γ η site slot w t rs err (Some x) Hx
      with "Hx Hw") as "(Hx & Ht & Hy)".
    iEval (rewrite Hy) in "Ht Hy".
    iPoseProof (exact_exchange outside fixed ptr site (slot w) (slot t) (with_indicator rs err)
      with "[Hcounts]") as "Hcounts"; first by rewrite Hx.
    iPoseProof (wp_exact_release γ η outside fixed ptr xdec dealloc _ t rs err _ Hshared
      with "Hdec Hy [$Ht Hcounts]") as "Hrun"; first by rewrite register_indicator -Hy.
    iApply (wp_wand with "Hrun"). iIntros (_) "Ht". by iFrame.
  Qed.
End Fields.
