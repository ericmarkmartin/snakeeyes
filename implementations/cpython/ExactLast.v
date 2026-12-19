From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects LastRoot CacheProgram.
From SnakeEyes.Iris Require Import Ownership RegisteredHeap CountedGraph RegisteredRoots.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment ReferenceCounts Immortal Decrement SharedCount
  Release DropContinuation ObjectRelease ExactCounts ExactRoots.

Local Open Scope Z_scope.

Section Last.
  Context `{Countable Id}.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (x : Id).

  Definition exact_last h rs x :=
    fixed x = false ∧ outside x = 0%nat ∧ last_root h rs x = true.

  Lemma exact_one h rs x :
    exact_last h rs x -> exact_value outside fixed h (register rs (Some x)) x = 1.
  Proof.
    intros (Hx & Houtside & Hlast).
    apply last_root_exact in Hlast as [Hfree Hno].
    have Hnone : x ∉ graph_incoming h.
    { rewrite graph_incoming_spec. intros (y & d & Hd & Hedge). by eapply Hno. }
    rewrite elem_of_multiplicity in Hfree. rewrite elem_of_multiplicity in Hnone.
    rewrite /register (exact_extra _ _ _ _ _ Hx) /exact_value Hx /represented_refs
      /external_count Houtside. lia.
  Qed.

  Context {W : Type} `{!refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).

  (* The remaining ghost occurrence authorizes the hand-off to a
     destructor. The physical count is already zero. No operation may
     treat the complete pre-decrement machine as available here. *)
  Definition exact_dying h (w : W) rs err x :=
    (whole γ η h w (register rs (Some x)) err ∗ root γ x ∗
      exact_others outside fixed ptr h (with_indicator rs err) x ∗
      full_count (ptr x) 0 1)%I.

  Theorem wp_exact_last xdec dealloc h w rs err x (Q : iProp Σ) :
    exact_last h (with_indicator rs err) x ->
    xdecref_entries xdec dealloc -∗ root γ x -∗
    current h w (register rs (Some x)) err -∗
    (exact_dying h w rs err x -∗ WP call_ptr dealloc (ptr x) {{ _, Q }}) -∗
    WP call_ptr xdec (ptr x) {{ _, Q }}.
  Proof.
    iIntros (Hlast) "Hdec Hx [Hw Hcounts] Hnext".
    iAssert (⌜live h x⌝)%I as %[d Hd].
    { iDestruct "Hw" as "[_ [Hs _]]". by iApply (root_live with "Hs Hx"). }
    iEval (rewrite register_indicator (exact_split _ _ _ _ _ _ _ Hd)
      (exact_one _ _ _ Hlast) /register exact_others_pin) in "Hcounts".
    iDestruct "Hcounts" as "[[Hlo Hhi] Hothers]".
    iApply (wp_xdec_nonnull with "Hdec"). iExists 1, 1%Qp.
    iSplit; first done. iSplitL "Hlo Hhi"; first by iApply (last_word with "Hlo Hhi").
    rewrite /release_next /=. iIntros "Hzero".
    by iApply ("Hnext" with "[$Hw $Hx $Hothers $Hzero]").
  Qed.
End Last.
