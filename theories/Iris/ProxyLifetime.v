From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Collection Tracing
  SequenceStorage DictWalk DictStorage GraphExtension GraphProxy.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  GraphRoots GraphReplies CountedGraph DictWalk DictStorage DictionaryState DictionaryCount
  GraphExtension.
From SnakeEyes.Iris Require Import Reference ObjectCall ProxyStorage GraphProxy.

Section Lifetime.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Local Notation state := (dictionary_world Id).
  Local Notation slot := (candidate p).
  Local Notation hold := (root γ).
  Local Notation receive := (graph_handle γ).
  Local Notation keep := (resources γ p).
  Local Notation count := (exact_state γ η κ δ p).
  Local Notation whole := (runtime γ η κ δ p).

  Local Notation source w x := (object_at (heap w) slot (record p x)).
  Local Notation dead w := (set_record w slot None).

  (* Release a caller-owned reference without touching the proxy edge.
     The base multiset is computed even when other aliases exist. *)
  Lemma drop_source w rs x :
    hold x -∗ count w rs None ==∗
    count w (rs ∖ {[+ x +]}) None.
  Proof.
    iIntros "Hx Hw".
    iAssert ⌜x ∈ rs⌝%I as %Hin.
    { iDestruct "Hw" as "[Hs _]". by iApply (root_present with "Hs Hx"). }
    have Heq : rs = (rs ∖ {[+ x +]}) ⊎ {[+ x +]} by multiset_solver.
    iEval (rewrite {1}Heq) in "Hw".
    iPoseProof (counted_drop γ δ heap (table_resources η κ keep) w _ None x
      (λ _, count w (rs ∖ {[+ x +]}) None) with "Hx Hw []") as "H"; first by iIntros.
    iMod (realize_drop γ (Some x) _ with "H") as (_) "H". done.
  Qed.

  Definition release : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, run (graph_drop γ) (Some x) (λ _, run (retire γ) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand (graph_drop γ) with "H").
    iIntros (_) "H". by iApply (run_wand (retire γ) with "H Hk").
  Defined.

  Lemma realize_release : realizable release.
  Proof.
    iIntros (x Φ) "H". iMod (realize_drop γ (Some x) _ with "H") as (_) "H".
    by iApply (realize_retire γ x).
  Qed.

  Lemma release_correct w rs err x :
    source w x -> slot ∉ with_indicator rs err -> no_incoming (heap w) slot ->
    hold slot -∗ count w (rs ⊎ {[+ slot +]}) err -∗
    run release slot (λ _, count (dead w) rs err).
  Proof.
    iIntros (Hx Hfree Hiso) "Hproxy Hw".
    iApply (counted_drop γ δ heap (table_resources η κ keep) w rs err slot
      with "Hproxy Hw"). iIntros "Hw".
    iAssert (count w rs err) with "[Hw]" as "Hw"; first done.
    rewrite /exact_state !storage /resources /room Hx.
    iDestruct "Hw" as "(Hs & He & Hbad & Hoom & %Houtside & Hd & _)".
    iApply (retire_in_store γ η κ w _ slot _ _ Houtside Hfree Hiso with "Hs Hd").
    iIntros "Hs Hdead". rewrite storage /heap /= lookup_insert_eq. by iFrame.
  Qed.

  (* A pending exception and any other aliases must be accounted for.
     The last isolated proxy may then be reclaimed without retiring its
     distinct source or reusing the identity. *)
  Lemma collect w rs err x :
    source w x -> slot ≠ x -> slot ∉ with_indicator rs err -> no_incoming (heap w) slot ->
    hold slot -∗ count w (rs ⊎ {[+ slot +]}) err ==∗
    count (dead w) rs err ∗ retired γ slot ∗
      ⌜live (heap (dead w)) x ∧ rows p (dead w) slot = None⌝.
  Proof.
    iIntros (Hx Hne Hfree Hiso) "Hproxy Hw".
    iDestruct (closed with "Hw") as %Hclosed.
    destruct (proj1 (Hclosed _ _ Hx) x (record_edge p x)) as [d Hd].
    iPoseProof (release_correct w rs err x Hx Hfree Hiso with "Hproxy Hw") as "H".
    iMod (realize_release slot _ with "H") as (_) "Hw".
    iAssert (retired γ slot) as "#Hdead".
    { rewrite /exact_state storage /resources /room /heap /= lookup_insert_eq.
      by iDestruct "Hw" as "(_ & _ & _ & _ & $)". }
    iModIntro. iFrame "Hw Hdead". iPureIntro. split; last apply rows_retired.
    exists d. by rewrite /object_at /heap /= lookup_insert_ne.
  Qed.
End Lifetime.
