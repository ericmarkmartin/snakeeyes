From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Weakrefs WeakStorage WeakHandoff ListenerProbe
  CacheProgram CacheScene ImportSurface ImportScene ByteImportRunner
  ByteImportScene ByteImportSchedule ByteLifetime.
From SnakeEyes.Iris Require Import Ownership Collection WeakStorage CountedTransition RegisteredResult
  ByteImportExample ImportPrefix ResultObserver.

Section Timing.
  Context {S E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id),
    !ghost_varG Σ (S * option Id)}.
  Variable p : program S Id.
  Variable hooks : weak_hooks Id E.
  Variable h : object_heap Id.
  Variable ref obj cb : Id.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation observing := (observed hooks h ref obj cb γ η κ).
  Local Notation drop := (release_framed hooks h ref obj cb γ η p κ).
  Local Notation saved := (watching hooks h ref obj cb).
  Local Notation sees := (read_weak (stored_weak hooks) AcquireTarget ref saved (Returned (Some obj)) saved).

  (* Release the absolute name, then the candidate, then the decoded
     name. None is the caller's result, even when the identities agree.
     Each intermediate state supports a temporary strong acquisition. *)
  Lemma drop_temporaries rs key s :
    let after := dispose p key None (dispose p obj None (dispose p key None s)) in
    root γ key -∗ root γ key -∗ root γ obj -∗
    observing (rs ⊎ {[+ key +]} ⊎ {[+ key +]} ⊎ {[+ obj +]}) s ==∗
    observing rs after ∗ ⌜sees⌝.
  Proof.
    iIntros (after) "Hname Habs Htmp H".
    have Hswap : rs ⊎ {[+ key +]} ⊎ {[+ key +]} ⊎ {[+ obj +]} =
      rs ⊎ {[+ key +]} ⊎ {[+ obj +]} ⊎ {[+ key +]} by multiset_solver.
    iEval (rewrite Hswap) in "H".
    iMod (drop _ s key with "Habs H") as "[H _]".
    iMod (drop _ _ obj with "Htmp H") as "[H _]".
    iApply (drop rs _ key with "Hname H").
  Qed.
End Timing.

Section Case.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat),
    !ghost_varG Σ (ImportScene.state * option nat)}.
  Local Notation data := (ObjectRecord 0 Objects.Ordinary ∅ []).
  Local Notation fields γ := (group_facts γ (delete transient (records pool))).
  Local Notation next := (ByteImportSchedule.delivered LastOwner).
  Local Notation last := (closed LastOwner).

  Definition selected γ η κ :=
    (fields γ ∗ object_fact γ transient 1 data ∗
     observed watch pool observer transient listener γ η κ ∅ next)%I.

  Definition retired_result γ η κ :=
    (fields γ ∗ finished watch pool observer transient listener γ η κ ∅ last)%I.

  Lemma select_result :
    ⊢ |==> ∃ γ η κ, selected γ η κ.
  Proof.
    iMod (start_empty LastOwner) as (γ η) "[Hfacts Hw]".
    have Hd : records pool !! transient = Some data by vm_compute.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hd)) in "Hfacts".
    iDestruct "Hfacts" as "[Hd Hfacts]".
    iMod (prepare_bytes (fixture LastOwner) pool γ η encoded (initial LastOwner)
      ∅ name (initial LastOwner) transient loaded (hooks_ready LastOwner)
      (decoder_ready LastOwner) decoded obtained with "Hw") as "(Hkey & Habs & Htmp & Hr)".
    iMod (observe_result watch pool observer transient listener γ η _ loaded
      observer_fresh observer_class listener_live eq_refl with "Hr") as (κ) "H".
    iMod (drop_temporaries finalizer_ops watch pool observer transient listener
      γ η κ ∅ name loaded with "Hkey Habs Htmp H") as "[H _]".
    iModIntro. iExists γ,η,κ. iFrame "Hd Hfacts". iExact "H".
  Qed.

  Lemma retire_result γ η κ :
    selected γ η κ ==∗ retired_result γ η κ.
  Proof.
    iIntros "[$ [Hd H]]".
    iMod (release_observed watch pool observer transient listener γ η finalizer_ops
      κ ∅ next data eq_refl none_live last_result with "Hd H") as "H". by iModIntro.
  Qed.

  Definition final_receipt :=
    tested watch pool observer transient listener ∧
    read_weak (stored_weak watch) AcquireTarget observer cleared (Returned None) cleared ∧
    clear_weakrefs (listener_cleanup watch) transient (expire watched transient) cleared.

  (* A reader can use the remaining weak reference after the C call.
     Closing this observer removes the last ordinary root as well. *)
  Theorem release_last γ η κ :
    retired_result γ η κ ==∗
    ⌜final_receipt⌝ ∗ fields γ ∗ retired γ transient ∗ retired γ observer ∗
    weak_origin κ observer WeakRef transient ∗ ghost_map_auth κ 1 (links cleared) ∗
    counted γ (weak_heap (expire cleared observer)) η last ∅ None.
  Proof.
    iIntros "[$ H]".
    iAssert (⌜final_receipt⌝)%I as %Hreceipt.
    { iDestruct "H" as "[%Hchecks _]".
      destruct Hchecks as [Htest [(_ & _ & Ha & _) Hrun]].
      iPureIntro. exact (conj Htest (conj Ha Hrun)). }
    iMod (release_observer watch pool observer transient listener γ η κ ∅ last
      last_observer with "H") as "H".
    iModIntro. iSplit; first done. iExact "H".
  Qed.
End Case.
