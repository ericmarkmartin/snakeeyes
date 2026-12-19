From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram LastRoot RootDrain QuietPrefix.
From SnakeEyes.Iris Require Import Ownership RootList CountedGraph QuietPrefix.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import DropContinuation ExactRoots ExactLast
  TupleFreeLoop TupleDropBound.

Section Queue.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Implicit Types (P : iProp Σ) (xs ys : list Id) (x : Id).

  (* [xs] lists the remaining drops in execution order. The slot array
     itself is in the opposite order. *)
  Definition drop_queue api xs P := release_slots api (ptr <$> rev xs) P.

  Lemma queue_cons api x xs P :
    drop_queue api (x :: xs) P =
      (WP call_ptr api (ptr x) {{ _, drop_queue api xs P }})%I.
  Proof.
    by rewrite /drop_queue /= fmap_app /= release_slots_snoc.
  Qed.

  Lemma queue_cat api xs ys P :
    drop_queue api (xs ++ ys) P = drop_queue api xs (drop_queue api ys P).
  Proof.
    induction xs as [|x xs IH]; first done. by rewrite /= !queue_cons IH.
  Qed.

  Context {W : Type} `{!objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Local Notation current := (exact_state (W:=W) γ η outside fixed ptr).
  Local Notation dying := (exact_dying (W:=W) outside fixed γ η ptr).
  Local Notation bounded := (below_immortal outside fixed).

  Theorem wp_quiet_queue xdec dealloc h w rs err xs P :
    bounded h (with_indicator rs err) xs -> quiet h (with_indicator rs err) xs ->
    xdecref_entries xdec dealloc -∗ list_roots γ xs -∗
    current h w (pinned rs xs) err -∗
    (current h w rs err -∗ P) -∗ drop_queue xdec xs P.
  Proof.
    induction xs as [|x xs IH].
    - rewrite pin_empty. iIntros (_ _) "_ _ Hw Hk". by iApply "Hk".
    - intros Hbound Hquiet.
      have Hshared := head_shared _ _ _ _ _ _ Hbound Hquiet.
      rewrite pins_indicator in Hshared. apply quiet_cons in Hquiet as [_ Hquiet].
      rewrite queue_cons pin_cons list_roots_cons.
      iIntros "#Hdec [Hx Hxs] Hw Hk".
      iPoseProof (wp_exact_release γ η outside fixed ptr xdec dealloc _ w _ err x Hshared
        with "Hdec Hx Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (_) "Hw".
      by iApply (IH (tail_below _ _ _ _ _ _ Hbound) Hquiet with "Hdec Hxs Hw Hk").
  Qed.

  Theorem wp_queue_handoff xdec dealloc h w rs err xs prefix x rest P :
    first h (with_indicator rs err) xs = Some (prefix,x,rest) ->
    bounded h (with_indicator rs err) xs -> fixed x = false -> outside x = 0%nat ->
    xdecref_entries xdec dealloc -∗ list_roots γ xs -∗
    current h w (pinned rs xs) err -∗
    (dying h w (pinned rs rest) err x -∗ list_roots γ rest -∗
      WP call_ptr dealloc (ptr x) {{ _, drop_queue xdec rest P }}) -∗
    drop_queue xdec xs P.
  Proof.
    intros Hfirst Hbound Hfixed Houtside.
    apply first_exact in Hfirst as (-> & Hquiet & Hlast).
    apply prefix_below in Hbound. rewrite pins_indicator in Hquiet.
    rewrite pins_indicator in Hlast. rewrite pins_indicator in Hbound.
    rewrite queue_cat pin_both list_roots_app list_roots_cons.
    iIntros "#Hdec [Hprefix [Hx Hrest]] Hw Hnext".
    iApply (wp_quiet_queue _ _ _ _ _ _ _ _ Hbound Hquiet with "Hdec Hprefix Hw").
    rewrite queue_cons pin_cons. iIntros "Hw".
    iApply (wp_exact_last outside fixed γ η ptr _ _ _ _ _ _ _ _ ltac:(by repeat split)
      with "Hdec Hx Hw"). iIntros "Hdying". by iApply ("Hnext" with "Hdying Hrest").
  Qed.
End Queue.
