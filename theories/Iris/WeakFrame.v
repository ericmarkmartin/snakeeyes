From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing EdgeTransfer LastRoot
  Weakrefs WeakStorage WeakHandoff WeakFrame.
From SnakeEyes.Iris Require Import Ownership WeakStorage WeakHandoff EdgeTransfer.

Section Clear.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Variable γ : object_names.
  Variable κ : gname.
  Local Notation hold := (root γ).
  Local Notation store := (weak_store γ κ).
  Local Notation fact x d := (object_fact γ x 1 d).
  Implicit Types (w : weak_world Id) (rs : gmultiset Id) (obj : Id).

  Definition remainder w rs obj d : iProp Σ :=
    if last_root (weak_heap w) rs obj then retired γ obj else fact obj d.

  Theorem release_one w rs obj d :
    store w (rs ⊎ {[+ obj +]}) -∗ hold obj -∗ fact obj d ==∗
    store (discharge w rs obj) rs ∗ remainder w rs obj d.
  Proof.
    iIntros "Hw Hr Hd". iMod (drop_weak_last with "Hw Hr") as "Hw".
    rewrite /discharge /remainder. destruct (last_root (weak_heap w) rs obj) eqn:Hlast.
    - iApply (expire_target with "Hw Hd").
      + exact (proj1 (proj1 (last_root_exact _ _ _) Hlast)).
      + exact (last_isolated _ _ _ Hlast).
    - by iFrame.
  Qed.

  Lemma release_final w rs obj d :
    last_root (weak_heap w) rs obj = true ->
    store w (rs ⊎ {[+ obj +]}) -∗ hold obj -∗ fact obj d ==∗
    store (expire w obj) rs ∗ retired γ obj.
  Proof.
    iIntros (Hlast) "Hw Hr Hd".
    iMod (release_one with "Hw Hr Hd") as "H".
    by iEval (rewrite /discharge /remainder Hlast) in "H".
  Qed.

  Lemma take_slot w rs src d pre post obj :
    extra_edges d = pre ++ obj :: post ->
    store w rs -∗ fact src d ==∗
    store (unlink w src d pre post) (rs ⊎ {[+ obj +]}) ∗
    fact src (omit_edge d pre post) ∗ hold obj.
  Proof.
    iIntros (Hslot) "[Hs Hlinks] Hd".
    iMod (take_edge γ (weak_heap w) rs src d pre post obj Hslot with "Hs Hd")
      as "[Hs [$ $]]". by iFrame.
  Qed.

  (* Use when the slot and the target can be owned separately. The
     lower-level take_slot also admits self-edges and defers cleanup. *)
  Lemma clear_slot w rs src d pre post obj record :
    let ready := unlink w src d pre post in
    extra_edges d = pre ++ obj :: post ->
    store w rs -∗ fact src d -∗ fact obj record ==∗
    store (discharge ready rs obj) rs ∗ fact src (omit_edge d pre post) ∗
    remainder ready rs obj record.
  Proof.
    iIntros (ready Hslot) "Hw Hd Hobj".
    iMod (take_slot w rs src d pre post obj Hslot with "Hw Hd") as "(Hw & $ & Hr)".
    iApply (release_one with "Hw Hr Hobj").
  Qed.

  (* A weak observation makes its own strong occurrence on a hit.
     If another owner still holds the target, the observer may release
     the temporary without changing the visible graph. *)
  Lemma read_kept {E} (hooks : weak_hooks Id E) w rs ref k obj :
    let value := weak_target (weak_heap w) obj in
    (live (weak_heap w) obj -> last_root (weak_heap w) rs obj = false) ->
    store w rs -∗ weak_origin κ ref k obj -∗ hold ref ==∗
    store w rs ∗ hold ref ∗
    ⌜read_weak (stored_weak hooks) AcquireTarget ref w (Returned value) w ∧
      ∀ x, value = Some x -> discharge w rs x = w⌝.
  Proof.
    iIntros (value Hkeep) "Hw Horigin Hr".
    iMod (acquire_target hooks γ κ w rs ref k obj with "Hw Horigin Hr")
      as "(Hw & $ & Hv & %Hread)".
    unfold value. destruct (weak_target (weak_heap w) obj) as [x|] eqn:Hx.
    - apply weak_target_exact in Hx as [<- Hlive].
      iMod (drop_weak_last with "Hw Hv") as "$".
      iPureIntro. split; first done. intros y [= <-]. by apply discharge_kept, Hkeep.
    - iFrame "Hw". iPureIntro. split; first done. intros y. discriminate.
  Qed.
End Clear.
