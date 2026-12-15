From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership Reference.

(* One optional queued object per registered thread. The synchronous
   exception indicator is a separate root, framed across each update. *)
Section AsyncStorage.
  Context {E : Type} `{Countable T, Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ T (option Id)}.
  Variable γ : object_names.
  Variable exception_object : E -> Id.
  Implicit Types (κ : gname) (m : gmap T (option Id)) (t : T) (x y : Id)
    (old next : option Id) (h : object_heap Id) (err : option E).

  Definition queue_store κ m : iProp Σ := ghost_map_auth κ 1 m.
  Definition slot_owner κ t old : iProp Σ :=
    (t ↪[κ] old ∗ indicator_root γ id old)%I.

  Lemma new_queue : ⊢ |==> ∃ κ, queue_store κ ∅.
  Proof. exact (ghost_map_alloc_empty (K:=T) (V:=option Id)). Qed.

  Lemma new_slot κ m t :
    m !! t = None -> queue_store κ m ==∗ queue_store κ (<[t := None]> m) ∗ slot_owner κ t None.
  Proof.
    iIntros (Hfresh) "Hm". iMod (ghost_map_insert t None with "Hm") as "[Hm Ht]"; first done.
    iModIntro. rewrite /slot_owner /=. by iFrame.
  Qed.

  Lemma slot_lookup κ m t old :
    queue_store κ m -∗ slot_owner κ t old -∗ ⌜m !! t = Some old⌝.
  Proof. iIntros "Hm [Ht _]". iApply (ghost_map_lookup with "Hm Ht"). Qed.

  Lemma queued_live κ t x h err :
    graph_state γ exception_object h err -∗ slot_owner κ t (Some x) -∗ ⌜live h x⌝.
  Proof.
    iIntros "H [_ Hx]". iDestruct "H" as (roots) "[Hstore _]".
    iApply (root_live with "Hstore Hx").
  Qed.

  (* Exchange transfers the displaced root to the cleanup continuation.
     The caller and slot now own distinct references, including when
     the displaced object is the same as the newly queued one. *)
  Lemma exchange_slot κ m t old next h err :
    graph_state γ exception_object h err -∗ queue_store κ m -∗ slot_owner κ t old -∗
    indicator_root γ id next ==∗
    graph_state γ exception_object h err ∗ queue_store κ (<[t := next]> m) ∗
      slot_owner κ t next ∗ indicator_root γ id next ∗ indicator_root γ id old.
  Proof.
    iIntros "Hgraph Hm [Ht Hold] Hnext".
    iMod (ghost_map_update next with "Hm Ht") as "[Hm Ht]".
    iFrame "Hm Hold". destruct next as [x|]; last by rewrite /slot_owner /=; iFrame.
    iDestruct "Hgraph" as (roots) "[Hstore Herr]".
    iMod (root_duplicate with "Hstore Hnext") as "(Hstore & Hnext & Hqueued)".
    iModIntro. iSplitL "Hstore Herr"; first (iExists _; by iFrame).
    rewrite /slot_owner /=. by iFrame.
  Qed.

  (* Removal hands the object to either delivery or cleanup. No claim
     about the outcome of trying to raise this object is made here. *)
  Lemma take_slot κ m t old :
    queue_store κ m -∗ slot_owner κ t old ==∗
    queue_store κ (<[t := None]> m) ∗ slot_owner κ t None ∗ indicator_root γ id old.
  Proof.
    iIntros "Hm [Ht Hold]". iMod (ghost_map_update None with "Hm Ht") as "[Hm Ht]".
    iModIntro. rewrite /slot_owner /=. by iFrame.
  Qed.

  Lemma delete_empty_slot κ m t :
    queue_store κ m -∗ slot_owner κ t None ==∗ queue_store κ (delete t m).
  Proof. iIntros "Hm [Ht _]". iApply (ghost_map_delete with "Hm Ht"). Qed.

  (* A nested cancellation observes the replacement while cleanup still
     owns the displaced object. The caller keeps its own argument alive
     through both releases, even when x and y alias. *)
  Theorem reentrant_cancel κ m t x y h err :
    graph_state γ exception_object h err -∗ queue_store κ m -∗
    slot_owner κ t (Some x) -∗ root γ y ==∗
    graph_state γ exception_object h err ∗ queue_store κ (<[t := None]> m) ∗
      slot_owner κ t None ∗ root γ y ∗ ⌜live h y⌝.
  Proof.
    iIntros "Hgraph Hm Ht Hy".
    iMod (exchange_slot _ _ _ _ (Some y) with "Hgraph Hm Ht Hy")
      as "(Hgraph & Hm & Ht & Hy & Hx)".
    iDestruct (queued_live with "Hgraph Ht") as %Hlive.
    iMod (take_slot with "Hm Ht") as "(Hm & Ht & Hqueued)".
    iMod (graph_release with "Hgraph Hqueued") as "Hgraph".
    iMod (graph_release with "Hgraph Hx") as "Hgraph".
    rewrite insert_insert_eq. iModIntro. by iFrame.
  Qed.
End AsyncStorage.
