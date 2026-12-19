From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects LastRoot CacheProgram RootDrain QuietPrefix.
From SnakeEyes.Iris Require Import Ownership RootList CountedGraph RegisteredHeap.
Require SnakeEyes.Iris.RegisteredAlias.

Section Prefix.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (w : W)
    (err : option Id) (x : Id) (xs ys rest : list Id).

  Lemma pins_indicator rs xs err :
    pinned (with_indicator rs err) xs = with_indicator (pinned rs xs) err.
  Proof. destruct err; rewrite /pinned /=; multiset_solver. Qed.

  (* Non-final releases in this profile do not change the object heap.
     The pending indicator retains its own counted occurrence. *)
  Lemma drain h w rs err xs :
    quiet h (with_indicator rs err) xs ->
    whole γ η h w (pinned rs xs) err -∗ list_roots γ xs ==∗ whole γ η h w rs err.
  Proof.
    induction xs as [|x xs IH]; first by rewrite pin_empty; iIntros (_) "$ _".
    intros Hquiet. apply quiet_cons in Hquiet as [Hx Hxs].
    rewrite pin_cons list_roots_cons. iIntros "[Hfacts Hw] [Hx Hxs]".
    iMod (RegisteredAlias.release γ h η w (pinned rs xs) err (Some x)
      with "Hw Hx") as "Hw".
    iApply (IH Hxs with "[Hfacts Hw] Hxs"). by iFrame.
  Qed.

  Theorem finished h w rs err xs :
    first h (with_indicator rs err) xs = None ->
    whole γ η h w (pinned rs xs) err -∗ list_roots γ xs ==∗ whole γ η h w rs err.
  Proof. rewrite first_none. apply drain. Qed.

  (* Consume only the initial non-final occurrences. Pass the next
     object and the entire suffix to the finalizer protocol. *)
  Theorem handoff h w rs err xs ys x rest :
    first h (with_indicator rs err) xs = Some (ys,x,rest) ->
    whole γ η h w (pinned rs xs) err -∗ list_roots γ xs ==∗
      whole γ η h w (register (pinned rs rest) (Some x)) err ∗
      root γ x ∗ list_roots γ rest ∗
      ⌜last_root h (with_indicator (pinned rs rest) err) x = true⌝.
  Proof.
    rewrite first_exact !pins_indicator. intros (-> & Hquiet & Hlast).
    rewrite pin_both list_roots_app list_roots_cons. iIntros "Hw [Hys [$ $]]".
    iMod (drain _ _ _ _ _ Hquiet with "Hw Hys") as "Hw".
    iEval (rewrite pin_cons) in "Hw". by iFrame.
  Qed.
End Prefix.
