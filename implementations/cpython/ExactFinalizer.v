From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership RegisteredHeap CountedGraph RegisteredRoots.
Require SnakeEyes.Iris.RegisteredAlias.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Probe Immortal ReleaseCode FinalizerFromDealloc
  FinalizerMark FinalizerGate FinalizerDispatch FinalizerRun ExactCounts ExactRoots
  ExactLast ExactTemporary.

Local Open Scope Z_scope.

Section Finalize.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).
  Local Notation dying := (exact_dying (W:=W) outside fixed γ η ptr).
  Local Notation others := (exact_others outside fixed ptr).
  Local Notation value := (exact_value outside fixed).
  Local Notation plus rs err x := (register (with_indicator rs err) (Some x)).

  (* At zero the ghost root still authorizes the hand-off to
     retirement. Resurrection consumes only the temporary root
     and restores the ordinary live-object state. *)
  Definition after_finalizer h (w : W) rs err x (n : Z) :=
    if decide (n = 1) then dying h w rs err x else current h w rs err.

  Lemma resume_counts h (w : W) rs err x d n :
    object_at h x d -> fixed x = false ->
    value h (plus rs err x) x = n -> 0 < n ≤ max_int i32 ->
    whole γ η h w (register rs (Some x)) err -∗ root γ x -∗
    others h (with_indicator rs err) x -∗ full_count (ptr x) (n-1) 1 ==∗
    after_finalizer h w rs err x n.
  Proof.
    iIntros (Hx Hfixed Hvalue Hrange) "[Hfacts Hw] Hx Hothers Hcount".
    rewrite /after_finalizer. case_decide as Heq.
    - have Hz : n - 1 = 0 by lia. iEval (rewrite Hz) in "Hcount".
      iModIntro. by iFrame.
    - iMod (RegisteredAlias.release γ h η w rs err (Some x) with "Hw Hx") as "Hw".
      iModIntro. rewrite /exact_state (exact_split _ _ _ _ _ _ _ Hx).
      rewrite /register (exact_extra _ _ _ _ _ Hfixed) in Hvalue.
      have He : value h (with_indicator rs err) x = n - 1 by lia.
      have Hr : 0 ≤ n - 1 < max_int u32.
      { change (0 < n ≤ 2147483647) in Hrange. change (0 ≤ n - 1 < 4294967295). lia. }
      rewrite He (exact_words _ _ Hr). by iFrame.
  Qed.

  (* Recompute the count from the callback's returned heap and root
     multiset. They may differ from the originals. The signed guard
     is used only for ordinary counts in its represented range. *)
  Theorem wp_exact_finalizer api e env x t fn flags k
      h (w : W) rs err d h' (w' : W) rs' err' d' n (P Q : iProp Σ) :
    skip_finalizer flags k = false -> object_at h x d ->
    exact_last outside fixed h (with_indicator rs err) x ->
    object_at h' x d' -> value h' (plus rs' err' x) x = n -> 0 < n ≤ max_int i32 ->
    finalizer_type_reader env (ptr x) t P -∗
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗
    dying h w rs err x -∗ finalizer_resources P (ptr x) t (Some fn) flags k -∗
    (current h w (register rs (Some x)) err -∗
      finalizer_resources P (ptr x) t (Some fn) flags k -∗
      WP call_ptr (fn_loc fn) (ptr x) {{ _,
        current h' w' (register rs' (Some x)) err' ∗
        finalizer_resources P (ptr x) t (Some fn) flags k ∗ Q }}) -∗
    WP call_ptr api (ptr x) {{ v,
      ⌜val_to_Z v i32 = Some (if decide (n = 1) then 0 else -1)⌝ ∗
      after_finalizer h' w' rs' err' x n ∗
      finalizer_resources P (ptr x) t (Some fn) flags (marked_link k) ∗ Q }}.
  Proof.
    iIntros (Hskip Hx Hlast Hx' Hn Hr)
      "Hread Hapi Henv Hcheck (Hw & Hx & Hothers & Hzero) Hview Hcallback".
    set R := (whole γ η h' w' (register rs' (Some x)) err' ∗
      others h' (with_indicator rs' err') x ∗ Q)%I.
    iPoseProof (wp_finalize_mortal_with api e env (ptr x) t fn flags k n P R Hskip Hr
      with "Hread Hapi Henv Hcheck Hzero Hview [Hw Hothers Hcallback]") as "H".
    - iIntros "Hone Hview". iApply (wp_wand with "(Hcallback [Hw Hothers Hone] Hview)").
      + iApply (exact_temporary_only _ _ _ _ _ _ _ _ _ _ _ Hx Hlast). by iFrame.
      + iIntros (_) "(Hw & Hview & HQ)".
        have Hr' : 0 ≤ n < max_int u32.
        { change (0 < n ≤ 2147483647) in Hr. change (0 ≤ n < 4294967295). lia. }
        iDestruct (exact_temporary _ _ _ _ _ _ _ _ _ _ _ _ Hx' Hn Hr' with "Hw")
          as "(Hw & Hothers & Hone)".
        rewrite /R. by iFrame.
    - iApply wp_fupd. iApply (wp_wand with "H").
      iIntros (v) "($ & Hword & $ & Hw & Hothers & $)".
      by iMod (resume_counts _ _ _ _ _ _ _ Hx' (proj1 Hlast) Hn Hr
        with "Hw Hx Hothers Hword") as "$".
  Qed.
End Finalize.
