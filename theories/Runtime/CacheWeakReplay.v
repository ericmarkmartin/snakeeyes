From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules Weakrefs ImportCache
  CacheStatus CacheReplay CacheBorrow.

Section Replay.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation weak := (weak_ops m).
  Local Notation release := (release_value (module_ops m)).
  Local Notation make x := (make_weak weak WeakRef x None).

  Lemma replaced_miss name first other w read ready seen mid after :
    first ≠ none_value (module_ops m) -> other ≠ first ->
    effect_at (find m name) w (Returned (Some first)) read ->
    effect_at (ensure_initialized m name first) read (Returned tt) ready ->
    effect_at (find m name) ready (Returned (Some other)) seen ->
    (∀ last, release other None seen last <-> last = mid) ->
    (∀ last, release first None mid last <-> last = after) ->
    effect_at (get_module m name) w (Returned None) after.
  Proof.
    intros Hobj Hne Hfirst Hinit Hsecond Hdrop Hdone out final.
    rewrite (second_read m name first w read Hobj Hfirst _ _ _ Hinit Hsecond) /retirement.
    destruct (same m other first); first congruence. split.
    - intros [-> (saved & Hother & Hold)]. apply Hdrop in Hother as ->.
      by apply Hdone in Hold.
    - intros [-> ->]. split; first done. exists mid. by rewrite Hdrop Hdone.
  Qed.

  Lemma creation_failed obj w e failed out after :
    effect_at (make obj) w (Raised e) failed ->
    borrow_module m obj w out after <-> out = Raised e ∧ release obj (Some e) failed after.
  Proof.
    intros Hmake. split.
    - intros (r & closed & (mid & Hread & Hd) & Hrest).
      apply Hmake in Hread as [-> ->]. destruct Hrest as [-> ->]. done.
    - intros [-> Hd]. exists (Raised e),after. split; last done.
      exists failed. split; last done. by apply Hmake.
  Qed.

  (* Only the actual observed target is needed for this reduction.
     A successful read returned a temporary target root, and it too
     must be released before a borrowed result can be used. *)
  Definition handoff obj (target : option O) closed out after :=
    match target with
    | None => ∃ e, out = Raised e ∧ unretained m closed e after
    | Some x => x = obj ∧ out = Returned x ∧ release x None closed after
    end.

  Theorem borrow_at obj ref w made seen target closed out after :
    effect_at (make obj) w (Returned ref) made ->
    (∀ last, release obj None made last <-> last = seen) ->
    weak_view weak seen ref = Some (WeakEntry WeakRef target None) ->
    (∀ last, release ref None seen last <-> last = closed) ->
    borrow_module m obj w out after <-> handoff obj target closed out after.
  Proof.
    intros Hmake Hd Hview Hr.
    have Hfirst : effect_at (prepare m obj) w (Returned ref) seen.
    { exact (cleanup_at _ _ _ _ _ _ _ Hmake Hd). }
    have Hlock : effect_at (lock m ref) seen (Returned target) closed.
    { intros r last. by rewrite (lock_at _ _ _ _ _ _ Hview) Hr. }
    rewrite /borrow_module (chain_at _ _ _ _ _ Hfirst) (chain_at _ _ _ _ _ Hlock).
    destruct target as [x|]; last done. by rewrite drop_success.
  Qed.

  Corollary add_at name obj ref w added made seen target closed out after :
    effect_at (add_ref m name) w (Returned obj) added ->
    effect_at (make obj) added (Returned ref) made ->
    (∀ last, release obj None made last <-> last = seen) ->
    weak_view weak seen ref = Some (WeakEntry WeakRef target None) ->
    (∀ last, release ref None seen last <-> last = closed) ->
    add_module m name w out after <-> handoff obj target closed out after.
  Proof.
    intros Hadd Hmake Hd Hview Hr. rewrite /add_module (chain_at _ _ _ _ _ Hadd).
    exact (borrow_at _ _ _ _ _ _ _ _ _ Hmake Hd Hview Hr).
  Qed.

  Lemma fallback_at name w missed out after :
    effect_at (get_module m name) w (Returned None) missed ->
    get_or_add m name w out after <-> add_module m name missed out after.
  Proof. intros Hmiss. by rewrite /get_or_add (chain_at _ _ _ _ _ Hmiss). Qed.
End Replay.
