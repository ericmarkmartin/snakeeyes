From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership CountedGraph.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Probe GCHeader ReleaseCode FinalizerMark FinalizerGate
  FinalizerFromDealloc FinalizerDispatch FinalizerRun ExactCounts ExactRoots ExactLast
  ExactFinalizer ArgumentPayloadCode ArgumentPayloadDealloc.

Local Open Scope Z_scope.

Section Keep.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).
  Local Notation dying := (exact_dying (W:=W) outside fixed γ η ptr).
  Local Notation value := (exact_value outside fixed).
  Local Notation view x t := (finalizer_resources (type_word (ptr x) t) (ptr x) t).

  (* Extra ownership obtained during tp_finalize keeps the block
     alive. The generated destructor takes its early return without
     needing any permission to call a decrement or free function. *)
  Theorem wp_payload_resurrected destroy api free drop e env x t fn flags k
      h (w : W) rs err d h' (w' : W) rs' err' d' n (Q : iProp Σ) :
    skip_finalizer flags k = false -> object_at h x d ->
    exact_last outside fixed h (with_indicator rs err) x ->
    object_at h' x d' ->
    value h' (register (with_indicator rs' err') (Some x)) x = n ->
    1 < n ≤ max_int i32 ->
    fntbl_entry destroy (impl_argument_payload_dealloc api free drop) -∗
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗
    dying h w rs err x -∗ view x t (Some fn) flags k -∗
    (current h w (register rs (Some x)) err -∗ view x t (Some fn) flags k -∗
      WP call_ptr (fn_loc fn) (ptr x) {{ _,
        current h' w' (register rs' (Some x)) err' ∗ view x t (Some fn) flags k ∗ Q }}) -∗
    WP call_ptr destroy (ptr x) {{ _, current h' w' rs' err' ∗
      view x t (Some fn) flags (marked_link k) ∗ Q }}.
  Proof.
    iIntros (Hskip Hx Hlast Hx' Hn Hr)
      "Hdestroy Hapi Henv Htest Hw Hview Hcallback".
    iApply (wp_payload_dealloc with "Hdestroy").
    iPoseProof (wp_exact_finalizer γ η outside fixed ptr api e env x t fn flags k
      h w rs err d h' w' rs' err' d' n (type_word (ptr x) t) Q
      Hskip Hx Hlast Hx' Hn ltac:(lia)
      with "[] Hapi Henv Htest Hw Hview Hcallback") as "H".
    { iApply finalizer_full. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite /after_finalizer) in "H".
    destruct (decide (n = 1)); first lia.
    by iExists (-1).
  Qed.
End Keep.
