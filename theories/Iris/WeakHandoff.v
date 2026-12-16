From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage WeakHandoff.
From SnakeEyes.Iris Require Import Ownership Reference WeakStorage.

Section Release.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Implicit Types (γ : object_names) (κ : gname) (w : weak_world Id)
    (roots : gmultiset Id) (ref obj : Id).

  Lemma drop_weak_last γ κ w roots obj :
    weak_store γ κ w (roots ⊎ {[+ obj +]}) -∗ root γ obj ==∗
    weak_store γ κ w roots.
  Proof.
    iIntros "Hw Hr". iMod (release_weak_root with "Hw Hr") as "Hw".
    have Heq : (roots ⊎ {[+ obj +]}) ∖ {[+ obj +]} = roots.
    { apply gmultiset_eq. intros x. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    by rewrite Heq.
  Qed.

  Lemma drop_weak_before γ κ w roots obj ref :
    weak_store γ κ w (roots ⊎ {[+ obj +]} ⊎ {[+ ref +]}) -∗ root γ obj ==∗
    weak_store γ κ w (roots ⊎ {[+ ref +]}).
  Proof.
    rewrite -(assoc_L (⊎)) (comm_L (⊎) {[+ obj +]}) (assoc_L (⊎)).
    apply drop_weak_last.
  Qed.

  Lemma weak_root_live γ κ w roots obj :
    weak_store γ κ w roots -∗ root γ obj -∗ ⌜live (weak_heap w) obj⌝.
  Proof. iIntros "[Hs _] Ho". iApply (root_live with "Hs Ho"). Qed.

  Lemma promote_weak_live γ κ w roots obj :
    live (weak_heap w) obj ->
    weak_store γ κ w roots ==∗
    weak_store γ κ w (roots ⊎ {[+ obj +]}) ∗ root γ obj.
  Proof.
    iIntros (Hlive) "[Hs Hm]".
    iMod (root_acquire _ _ _ _ Hlive with "Hs") as "[Hs $]". by iFrame.
  Qed.

  Lemma expire_target γ κ w roots obj d :
    obj ∉ roots -> no_incoming (weak_heap w) obj ->
    weak_store γ κ w roots -∗ object_fact γ obj 1 d ==∗
    weak_store γ κ (expire w obj) roots ∗ retired γ obj.
  Proof.
    iIntros (Hfree Hedges) "[Hs Hm] Hd".
    iMod (object_retire _ _ _ _ _ Hfree Hedges with "Hs Hd") as "[Hs $]".
    by iFrame.
  Qed.

  Context {E : Type}.
  Variable hooks : weak_hooks Id E.

  (* The caller retains independent owners of the weak reference and
     any other objects in roots. Consume just the temporary weak root
     and deliver a strong occurrence exactly when the lock succeeded. *)
  Theorem acquire_then_close γ κ w roots ref k obj :
    let result := weak_target (weak_heap w) obj in
    let more := match result with Some x => roots ⊎ {[+ x +]} | None => roots end in
    weak_store γ κ w (roots ⊎ {[+ ref +]}) -∗ weak_origin κ ref k obj -∗
    root γ ref ==∗
    weak_store γ κ w more ∗ indicator_root γ id result ∗
    ⌜read_weak (stored_weak hooks) AcquireTarget ref w (Returned result) w⌝.
  Proof.
    iIntros (result more) "Hw #Horigin Href".
    iMod (acquire_target hooks γ κ w _ ref k obj with "Hw Horigin Href")
      as "(Hw & Href & Hobj & %Hread)".
    iFrame "Hobj". iSplitL; last done.
    unfold more, result. destruct (weak_target (weak_heap w) obj) as [y|].
    - iApply (drop_weak_before with "Hw Href").
    - iApply (drop_weak_last with "Hw Href").
  Qed.
End Release.
