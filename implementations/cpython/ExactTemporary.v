From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership RegisteredHeap CountedGraph RegisteredRoots.
From SnakeEyes.CPython Require Import Increment Immortal CountWord SharedCount ExactCounts
  ExactRoots ExactLast.

Local Open Scope Z_scope.

Section Words.
  Context `{!refinedcG Σ}.

  (* A non-saturated low word requires the full write share. The
     converse uses the bytes supplied by the full access, including
     the upper half that the increment alone would not expose. *)
  Lemma exact_words p n :
    0 ≤ n < max_int u32 -> count_words p n ⊣⊢ full_count p n 1.
  Proof.
    intros Hn. iSplit.
    - iIntros "[Hlo Hhi]".
      iDestruct (join_count with "Hlo Hhi") as (q [Heq| ->]) "[H _]"; [lia|done].
    - have Hlow : low_word p = p by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
      have Hfull : full_word p = p by rewrite /full_word /GetMemberLoc /= shift_loc_0.
      iIntros "(#Hb & %Ha & %v & %Hv & Hv)". rewrite Hfull in Ha.
      have Hrange : n ∈ u32 by change (0 ≤ n ≤ 4294967295); change (0 ≤ n < 4294967295) in Hn; lia.
      destruct (split_words v n Hrange Hv) as (lo & hi & -> & Hlo & Hhi).
      iEval (rewrite Hfull heap_mapsto_app (val_to_Z_length _ _ _ Hlo)) in "Hv".
      iDestruct "Hv" as "[Hlo Hhi]".
      rewrite /count_words /low_count /upper_half Hlow Hfull.
      iSplitL "Hlo".
      + iFrame "Hb". iSplit.
        * iPureIntro. apply (has_layout_loc_trans _ _ _ Ha). change (2 ≤ 3)%nat. lia.
        * iExists lo, 1%Qp. iFrame. iPureIntro. by split; [|right].
      + iSplit; first done. iExists hi. iSplit; done.
  Qed.
End Words.

Section Ledger.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).

  (* The finalizer runs with one temporary occurrence. Separate the
     exact word even on a return path with additional owners. *)
  Lemma exact_temporary h (w : W) rs err x d n :
    object_at h x d ->
    exact_value outside fixed h (register (with_indicator rs err) (Some x)) x = n ->
    0 ≤ n < max_int u32 ->
    current h w (register rs (Some x)) err ⊣⊢
      whole γ η h w (register rs (Some x)) err ∗
      exact_others outside fixed ptr h (with_indicator rs err) x ∗
      full_count (ptr x) n 1.
  Proof.
    intros Hx Hvalue Hn.
    by rewrite /exact_state register_indicator (exact_split _ _ _ _ _ _ _ Hx)
      Hvalue /register exact_others_pin (exact_words _ _ Hn) (comm _ (full_count _ _ _)).
  Qed.

  Lemma exact_temporary_only h (w : W) rs err x d :
    object_at h x d -> exact_last outside fixed h (with_indicator rs err) x ->
    current h w (register rs (Some x)) err ⊣⊢
      whole γ η h w (register rs (Some x)) err ∗
      exact_others outside fixed ptr h (with_indicator rs err) x ∗
      full_count (ptr x) 1 1.
  Proof.
    intros Hx Hlast. apply (exact_temporary _ _ _ _ _ _ _ Hx); [by apply exact_one|done].
  Qed.
End Ledger.
