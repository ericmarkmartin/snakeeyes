From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge ContextActions ContextCases
  ArgsFinalizer ArgumentSwap ArgumentOrder.
From SnakeEyes.Iris Require Import Ownership RegisteredHeap ContextRelease.
From SnakeEyes.CAPI Require Import Unary HandleTable.
From SnakeEyes.CPython Require Import ReleaseCode ReferenceWrappers DropContinuation
  ExactRoots ExactCountUpdate ArgumentDropPlan ArgumentExactFields ArgumentCallbackPlan.

Section State.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation current := (exact_state (W:=frame nat) γ η argument_outside argument_fixed ptr).
  Local Notation shared := (shared_after argument_outside argument_fixed).

  Definition callback_state w roots :=
    current (ContextEdge.heap site (slot w)) w roots None.

  (* Observing the setter's update and recording quiet decrements
     change the history without transferring an edge. *)
  Lemma record_step w t roots :
    slot t = slot w -> callback_state w roots ==∗ callback_state t roots.
  Proof.
    iIntros (Heq) "[Hw Hcounts]".
    iDestruct (RegisteredHeap.focus γ η site slot w roots None with "Hw") as "[Hw Hr]".
    iMod (ContextRelease.update γ η site slot w t roots None None Heq with "[] Hw")
      as "Hw"; first done.
    iModIntro. iSplitL "Hw Hr".
    - iApply (RegisteredHeap.focus γ η site slot t roots None). by iFrame.
    - by rewrite Heq.
  Qed.

  Lemma wp_callback_drop api xdec dealloc w roots x :
    shared (ContextEdge.heap site (slot w)) roots x ->
    fntbl_entry api (impl_Py_DecRef xdec) -∗ xdecref_entries xdec dealloc -∗
    root γ x -∗ callback_state w (register roots (Some x)) -∗
    WP call_ptr api (ptr x) {{ _, callback_state (release x None w) roots }}.
  Proof.
    iIntros (Hroom) "Hapi Hdec Hx Hw".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hapi").
    iApply wp_fupd.
    iPoseProof (wp_exact_release γ η argument_outside argument_fixed ptr xdec dealloc
      _ w roots None x Hroom with "Hdec Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hw".
    by iMod (record_step w (release x None w) roots eq_refl with "Hw") as "$".
  Qed.
End State.
