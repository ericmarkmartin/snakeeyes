From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage WeakHandoff
  Modules ImportCache CacheWeakGraph.
From SnakeEyes.Iris Require Import Ownership Reference WeakStorage WeakHandoff.

Section Stored.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Context {E : Type}.
  Variable hooks : weak_hooks Id E.
  Implicit Types (γ : object_names) (κ : gname) (w made seen : weak_world Id)
    (roots : gmultiset Id) (ref obj cls : Id) (q : Qp).
  Local Notation weak := (stored_weak hooks).
  Local Notation protects_record γ ref q cls :=
    (object_fact γ ref q (weak_record cls None)).

  Lemma record_bare γ κ w roots ref obj cls q :
    weak_store γ κ w roots -∗ weak_origin κ ref WeakRef obj -∗
    protects_record γ ref q cls -∗ ⌜bare_link w ref obj⌝.
  Proof.
    iIntros "Hw #Horigin Href".
    iDestruct (origin_view with "Hw Horigin") as %Hlink.
    iDestruct "Hw" as "[Hs _]".
    iDestruct (object_lookup with "Hs Href") as %Hd.
    iPureIntro. split; first done. by exists (weak_record cls None).
  Qed.

  (* A Python observer already holds a weakref. Reuse it without a
     callback, then release exactly the strong insertion result. The
     resulting store is ready for a possible retirement step. *)
  Lemma reuse_before γ κ w roots ref obj cls q :
    supports_weak hooks w obj ->
    weak_store γ κ w (roots ⊎ {[+ obj +]}) -∗ root γ obj -∗
    weak_origin κ ref WeakRef obj -∗ protects_record γ ref q cls ==∗
    weak_store γ κ w (roots ⊎ {[+ ref +]}) ∗ root γ ref ∗
    protects_record γ ref q cls ∗
    ⌜make_weak weak WeakRef obj None w (Returned ref) w⌝.
  Proof.
    iIntros (Hsupports) "Hw Hobj #Horigin Hrecord".
    iDestruct (record_bare with "Hw Horigin Hrecord") as %Hb.
    iDestruct (weak_root_live with "Hw Hobj") as %Hlive.
    have Hview := bare_view _ _ _ Hb.
    have Htarget : weak_target (weak_heap w) obj = Some obj by apply weak_target_exact.
    rewrite Htarget in Hview.
    iMod (reuse_weak hooks γ κ w _ ref WeakRef obj Hsupports Hview with "Hw")
      as "(Hw & $ & %Hmake)".
    iMod (drop_weak_before with "Hw Hobj") as "$". by iFrame.
  Qed.

  (* This part also works when creation allocated a fresh weakref.
     The store may have changed during the first release. The slot
     is protected by a fraction and the link is persistent. *)
  Lemma finish_transfer γ κ w made seen roots ref obj cls q result :
    make_weak weak WeakRef obj None w (Returned ref) made ->
    weak_target (weak_heap seen) obj = result ->
    let more := match result with Some x => roots ⊎ {[+ x +]} | None => roots end in
    weak_store γ κ seen (roots ⊎ {[+ ref +]}) -∗ root γ ref -∗
    weak_origin κ ref WeakRef obj -∗ protects_record γ ref q cls ==∗
    weak_store γ κ seen more ∗ indicator_root γ id result ∗
    protects_record γ ref q cls ∗
    ⌜transfer hooks w made seen ref obj result⌝.
  Proof.
    iIntros (Hmake <- more) "Hw Href #Horigin Hrecord".
    iDestruct (record_bare with "Hw Horigin Hrecord") as %Hb.
    iMod (acquire_then_close hooks γ κ seen roots ref WeakRef obj with "Hw Horigin Href")
      as "($ & $ & %Hread)".
    iFrame. iPureIntro. done.
  Qed.

  Theorem kept γ κ w roots ref obj cls q :
    supports_weak hooks w obj ->
    weak_store γ κ w (roots ⊎ {[+ obj +]}) -∗ root γ obj -∗
    root γ obj -∗ weak_origin κ ref WeakRef obj -∗ protects_record γ ref q cls ==∗
    weak_store γ κ w roots ∗ root γ obj ∗ protects_record γ ref q cls ∗
    ⌜transfer hooks w w w ref obj (Some obj) ∧ live (weak_heap w) obj⌝.
  Proof.
    iIntros (Hsupports) "Hw Htemp Howner #Horigin Hrecord".
    iMod (reuse_before _ _ _ _ _ _ _ _ Hsupports with "Hw Htemp Horigin Hrecord")
      as "(Hw & Href & Hrecord & %Hmake)".
    iDestruct (weak_root_live with "Hw Howner") as %Hlive.
    have Htarget : weak_target (weak_heap w) obj = Some obj by apply weak_target_exact.
    iMod (finish_transfer _ _ _ _ _ _ _ _ _ _ _ Hmake Htarget with "Hw Href Horigin Hrecord")
      as "(Hw & Htemp & $ & %Htransfer)".
    iMod (drop_weak_last with "Hw Htemp") as "Hw".
    iDestruct (weak_root_live with "Hw Howner") as %Hafter.
    by iFrame.
  Qed.

  Theorem evicted γ κ w roots ref obj cls q d :
    supports_weak hooks w obj -> obj ∉ roots -> obj ≠ ref ->
    no_incoming (weak_heap w) obj ->
    weak_store γ κ w (roots ⊎ {[+ obj +]}) -∗ root γ obj -∗
    object_fact γ obj 1 d -∗ weak_origin κ ref WeakRef obj -∗
    protects_record γ ref q cls ==∗
    weak_store γ κ (expire w obj) roots ∗ retired γ obj ∗ protects_record γ ref q cls ∗
    ⌜transfer hooks w w (expire w obj) ref obj None⌝.
  Proof.
    iIntros (Hsupports Habsent Hne Hedges) "Hw Htemp Hobj #Horigin Hrecord".
    iMod (reuse_before _ _ _ _ _ _ _ _ Hsupports with "Hw Htemp Horigin Hrecord")
      as "(Hw & Href & Hrecord & %Hmake)".
    have Hfree : obj ∉ roots ⊎ {[+ ref +]}.
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. tauto. }
    iMod (expire_target _ _ _ _ _ _ Hfree Hedges with "Hw Hobj") as "[Hw $]".
    have Htarget : weak_target (weak_heap (expire w obj)) obj = None.
    { by rewrite /weak_target /= lookup_insert_eq. }
    iMod (finish_transfer _ _ _ _ _ _ _ _ _ _ _ Hmake Htarget with "Hw Href Horigin Hrecord")
      as "($ & _ & $ & $)". done.
  Qed.
End Stored.
