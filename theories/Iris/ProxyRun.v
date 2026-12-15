From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup LookupProgram ProxyCallback.
From SnakeEyes.Iris Require Import Contract Ownership GraphTransition PoolCall
  LookupProgram ProgramRun ProxyCallback.

Definition receiver (proxy : bool) := if proxy then View else Dictionary.
Definition before (proxy : bool) :=
  if proxy then [Clear MissingError; Construct Marker; Hash Marker] else [Hash Marker].
Definition after_hash (proxy : bool) :=
  if proxy then cleared (before proxy) else reported (before proxy).
Definition final_world proxy := Release Marker :: Hash Marker :: after_hash proxy.

Section Run.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Local Notation pool_state γ η := (state (W:=world) γ pool η).

  Lemma initialize x k :
    ⊢ |==> ∃ γ η, pool_state γ η [] None ∗ root γ x ∗ root γ k ∗ root γ Marker.
  Proof.
    iMod (start_pool pool ([] : world) ({[+ x +]} ⊎ {[+ k +]} ⊎ {[+ Marker +]})
      pool_closed (λ y _, reserved_live y)) as (γ η) "[Hw Hrs]".
    rewrite !big_sepMS_disj_union !big_sepMS_singleton.
    iDestruct "Hrs" as "[[Hx Hk] Hm]". iModIntro. iExists γ,η. by iFrame.
  Qed.

  Variable γ : object_names.
  Variable η : gname.
  Local Notation runtime := (pool_state γ η).
  Local Notation hold := (root γ).

  (* The same first lookup is a miss in each case. Only the proxy
     performs a failed ordinary subscript and clears its exception. *)
  Lemma initial_miss proxy :
    let x := receiver proxy in
    hold x -∗ hold Marker -∗ runtime [] None ==∗
    hold x ∗ hold Marker ∗ runtime (before proxy) None.
  Proof.
    iIntros (x) "Hx Hk Hw".
    iMod (execute_optional γ pool η program reserved_live x Marker []
      with "Hx Hk Hw") as "(Hx & Hk & _ & Hw)".
    rewrite /x. destruct proxy; by iFrame.
  Qed.

  Lemma failed_hash proxy :
    let x := receiver proxy in
    hold x -∗ hold KeyRaise -∗ runtime (before proxy) None ==∗
    hold x ∗ hold KeyRaise ∗ runtime (after_hash proxy) None.
  Proof.
    destruct proxy; exact (execute_presence γ pool η program reserved_live _ _ _
      ReportUnraisable).
  Qed.

  (* The marker becomes visible after the callback even on error.
     The key aliases the hit, so two separate roots must come back. *)
  Lemma visible proxy :
    let x := receiver proxy in
    hold x -∗ hold Marker -∗ runtime (after_hash proxy) None ==∗
    hold x ∗ hold Marker ∗ hold Marker ∗ runtime (Hash Marker :: after_hash proxy) None.
  Proof.
    destruct proxy; exact (execute_optional γ pool η program reserved_live _ _ _).
  Qed.

  Lemma release_hit w :
    hold Marker -∗ runtime w None ==∗ runtime (Release Marker :: w) None.
  Proof.
    iIntros "Hm Hw".
    iAssert (run (discard γ pool η (release program)) Marker
      (λ _, runtime (Release Marker :: w) None))%I with "[Hm Hw]" as "H".
    { iApply (run_discard γ pool η (release program) Marker w with "Hm Hw"). by iIntros "$". }
    iMod (realize_discard γ pool η (release program) Marker _ with "H") as (_) "H". by iFrame.
  Qed.

  Lemma execute proxy :
    let x := receiver proxy in
    hold x -∗ hold KeyRaise -∗ hold Marker -∗ runtime [] None ==∗
    hold x ∗ hold KeyRaise ∗ hold Marker ∗ runtime (final_world proxy) None.
  Proof.
    iIntros (x) "Hx Hk Hm Hw".
    iMod (initial_miss proxy with "Hx Hm Hw") as "(Hx & Hm & Hw)".
    iMod (failed_hash proxy with "Hx Hk Hw") as "(Hx & Hk & Hw)".
    iMod (visible proxy with "Hx Hm Hw") as "(Hx & Hm & Hv & Hw)".
    iMod (release_hit with "Hv Hw") as "Hw". iModIntro. by iFrame.
  Qed.
End Run.

Section Fresh.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.

  Lemma from_empty proxy :
    ⊢ |==> ∃ γ η, root γ (receiver proxy) ∗ root γ KeyRaise ∗ root γ Marker ∗
      state γ pool η (final_world proxy) None.
  Proof.
    iMod (initialize (receiver proxy) KeyRaise) as (γ η) "(Hw & Hx & Hk & Hm)".
    iMod (execute γ η proxy with "Hx Hk Hm Hw") as "H". iModIntro. by iExists γ,η.
  Qed.

  Lemma pending_hash :
    ⊢ |==> ∃ γ η, root γ Dictionary ∗ root γ KeyRaise ∗ root γ Marker ∗
      state γ pool η (inserted KeyRaise []) (Some CallbackError).
  Proof.
    iMod (initialize Dictionary KeyRaise) as (γ η) "(Hw & Hx & Hk & Hm)".
    iMod (execute_presence γ pool η program reserved_live Dictionary KeyRaise [] Propagate
      with "Hx Hk Hw") as "(Hx & Hk & Hw)".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Fresh.
