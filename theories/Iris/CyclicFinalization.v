From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Tracing Weakrefs WeakStorage CyclicWeakrefs Finalizers.
From SnakeEyes.Iris Require Import Ownership Collection Tracing WeakStorage CyclicWeakrefs
  CyclicNotifications Finalizers.

Section Bridge.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id),
    !inG Σ (authR (gsetUR Id)), !ghost_mapG Σ Id bool}.
  Implicit Types (γ : object_names) (κ δ φ : gname)
    (w : cyclic_weak Id) (s : finalizer_world Id) (ref obj : Id).

  Definition current_weak w s := replace_heap w (graph s).

  Definition add_weak s ref cls cb :=
    FinalizerWorld (<[ref := Some (weak_record cls cb)]> (graph s))
      (roots s ⊎ {[+ ref +]}) (finalizers s).

  Lemma weak_during_finalization {E} (hooks : weak_hooks Id E) γ κ δ φ w s ref k obj listener :
    graph s !! ref = None -> registry w !! ref = None ->
    is_class (graph s) (weak_class hooks k) -> live (graph s) obj ->
    (forall cb, listener = Some cb -> live (graph s) cb) ->
    supports_weak hooks (underlying (current_weak w s)) obj ->
    let cls := weak_class hooks k in
    let after := register_cyclic (current_weak w s) ref cls k obj listener in
    cyclic_table κ δ w -∗ finalizer_store γ φ s ==∗
    cyclic_table κ δ after ∗ finalizer_store γ φ (add_weak s ref cls listener) ∗
    root γ ref ∗ weak_origin κ ref k obj ∗
    ⌜make_weak (cyclic_model hooks) k obj listener (current_weak w s) (Returned ref) after⌝.
  Proof.
    iIntros (Hfresh Hentry Hclass Hlive Hcb Hsupported cls after)
      "Ht ([Hs Hfacts] & Htable & %Harmed)".
    iMod (allocate_cyclic_weak hooks γ κ δ (current_weak w s) (roots s) ref k obj listener
      Hfresh Hentry Hclass Hlive Hcb Hsupported with "Ht Hs")
      as "(Ht & Hs & Hr & Horigin & Hd & %Hcreate)".
    iModIntro. iFrame "Ht Hr Horigin". iSplit; last done.
    rewrite /finalizer_store /add_weak /tracing_state /group_facts /records /= omap_insert /=.
    rewrite big_sepM_insert; last by rewrite lookup_omap Hfresh.
    iFrame. iPureIntro. intros x Hflag. by apply live_insert, Harmed.
  Qed.

  Definition final_clear w s := disconnect (current_weak w s) (dom (reclaimed s)).

  (* The second pass uses the graph and roots left by all callbacks.
     New weak references to the still-unreachable group are disconnected
     as well, with no opportunity to run another Python callback. *)
  Lemma silent_weak_sweep γ κ δ φ w s :
    ready s ->
    cyclic_table κ δ w -∗ finalizer_store γ φ s ==∗
    cyclic_table κ δ (current_weak (final_clear w s) (retire s)) ∗
    clear_history δ (disconnected (final_clear w s)) ∗
    finalizer_store γ φ (retire s) ∗ retired_facts γ (reclaimed s) ∗
    ⌜scheduled false (current_weak w s) (dom (reclaimed s)) []⌝.
  Proof.
    iIntros (Hready) "Ht Hs".
    iMod (clear_silently κ δ (current_weak w s) (roots s) with "Ht")
      as "(Ht & Hhistory & %Hsilent)".
    iMod (finish_collection _ _ _ Hready with "Hs") as "[Hs Hretired]".
    iModIntro. by iFrame.
  Qed.
End Bridge.
