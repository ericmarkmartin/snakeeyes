From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules Weakrefs ImportCache.

Section Borrow.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation weak := (weak_ops m).
  Local Notation release := (release_value (module_ops m)).
  Local Notation make x := (make_weak weak WeakRef x None).
  Local Notation read := (read_weak weak AcquireTarget).

  (* Creation returns a root for the weak reference. The temporary
     module root is released before the target is observed. *)
  Definition prepare x := cleanup release x (make x).
  Definition lock ref := cleanup release ref (read ref).
  Definition attempt x := chain (prepare x) lock.

  Definition linked x ref w seen := ∃ created,
    make x w (Returned ref) created ∧ release x None created seen.
  Definition tracks :=
    ∀ x ref w seen, linked x ref w seen ->
      ∃ y, weak_view weak seen ref = Some (WeakEntry WeakRef y None) ∧
        (y = Some x ∨ y = None).

  (* Closing the weak reference happens after observing the target.
     On a hit the new strong target occurrence survives this step. *)
  Definition observed x w target closed := ∃ ref seen,
    linked x ref w seen ∧
    weak_view weak seen ref = Some (WeakEntry WeakRef target None) ∧
    release ref None seen closed.

  Definition failed_creation x w e after := ∃ failed,
    make x w (Raised e) failed ∧ release x (Some e) failed after.

  Lemma lock_at ref seen t out after :
    weak_view weak seen ref = Some (WeakEntry WeakRef t None) ->
    lock ref seen out after <-> out = Returned t ∧ release ref None seen after.
  Proof.
    intros Hview. rewrite /lock /cleanup /read_weak Hview /=. split.
    - by intros (mid & [-> ->] & Hdrop).
    - intros [-> Hd]. by exists seen.
  Qed.

  Lemma attempt_success x w target after :
    tracks -> attempt x w (Returned target) after <-> observed x w target after.
  Proof.
    intros Htrack. unfold attempt. rewrite chain_returned. split.
    - intros (ref & seen & Hmake & Hlock).
      destruct (Htrack _ _ _ _ Hmake) as (y & Hview & _).
      destruct (proj1 (lock_at _ _ _ _ _ Hview) Hlock) as [Heq Hd].
      injection Heq as ->. by exists ref,seen.
    - intros (ref & seen & Hmade & Hview & Hd).
      exists ref,seen. split; first done. by apply (lock_at _ _ _ _ _ Hview).
  Qed.

  Lemma attempt_failure x w e after :
    tracks -> attempt x w (Raised e) after <-> failed_creation x w e after.
  Proof.
    intros Htrack. unfold attempt. rewrite chain_raised. split; last by left.
    intros [H|(ref & seen & Hmake & Hlock)]; first done.
    destruct (Htrack _ _ _ _ Hmake) as (y & Hview & _).
    by destruct (proj1 (lock_at _ _ _ _ _ Hview) Hlock) as [Hbad _].
  Qed.

  Lemma target_identity x w y after :
    tracks -> attempt x w (Returned (Some y)) after -> y = x.
  Proof.
    intros Htrack Hstep. apply attempt_success in Hstep; last done.
    destruct Hstep as (ref & seen & Hmake & Hview & _).
    destruct (Htrack _ _ _ _ Hmake) as (v & Hseen & Htarget).
    rewrite Hview in Hseen. injection Hseen as <-. destruct Htarget; congruence.
  Qed.

  Definition finish (target : option O) : effect W O E :=
    match target with
    | Some y => cleanup release y (succeed y)
    | None => reject (unretained m)
    end.

  Lemma finish_exact x w out after :
    tracks -> borrow_module m x w out after <-> chain (attempt x) finish w out after.
  Proof.
    intros Htrack. unfold borrow_module. rewrite -chain_assoc. split.
    - intros (r & mid & Hstep & Hrest).
      exists r,mid. split; first done. destruct r as [[y|]|e]; [by destruct Hrest|done|done].
    - intros (r & mid & Hstep & Hrest).
      exists r,mid. split; first done. destruct r as [[y|]|e]; [|done|done].
      split; last done. by eapply target_identity; eassumption.
  Qed.

  Theorem borrow_success x w y after :
    tracks -> borrow_module m x w (Returned y) after <->
      y = x ∧ ∃ closed, observed x w (Some x) closed ∧ release x None closed after.
  Proof.
    intros Htrack. rewrite finish_exact // chain_returned. split.
    - intros ([obj|] & closed & Hstep & Hrest); last by destruct Hrest as (e & Hbad & _).
      have Hobj := target_identity _ _ _ _ Htrack Hstep. subst obj.
      destruct Hrest as (last & [Heq ->] & Hd). injection Heq as ->.
      split; first done. exists closed. split; last done. by apply attempt_success.
    - intros [-> (closed & Hseen & Hdrop)]. exists (Some x),closed.
      split; [by apply attempt_success|by exists closed].
  Qed.

  Theorem borrow_failure x w e after :
    tracks -> borrow_module m x w (Raised e) after <->
      failed_creation x w e after ∨
      ∃ closed, observed x w None closed ∧ unretained m closed e after.
  Proof.
    intros Htrack. rewrite finish_exact // chain_raised (attempt_failure _ _ _ _ Htrack).
    split.
    - intros [H|([y|] & closed & Hseen & Hrest)]; first by left.
      + by destruct Hrest as (last & [Hbad _] & _).
      + destruct Hrest as (err & Heq & Hfailed). injection Heq as ->.
        right. exists closed. split; last done. by apply attempt_success.
    - intros [H|(closed & Hseen & Hfailed)]; first by left.
      right. exists None,closed. split; [by apply attempt_success|by exists e].
  Qed.

  (* A successful lock proves identity at the moment of observation.
     Publishing a borrow needs separate evidence that an owner remains
     after releasing both the weak reference and the target. *)
  Definition retained (live : W -> O -> Prop) :=
    ∀ x w closed after, observed x w (Some x) closed ->
      release x None closed after -> live after x.

  Corollary valid_borrow live x w y after :
    tracks -> retained live -> borrow_module m x w (Returned y) after -> live after y.
  Proof.
    intros Htrack Hsafe Hrun. apply (borrow_success _ _ _ _ Htrack) in Hrun
      as [-> (closed & Hseen & Hdrop)]. exact (Hsafe _ _ _ _ Hseen Hdrop).
  Qed.

  Corollary valid_add live name w x after :
    tracks -> retained live -> add_module m name w (Returned x) after -> live after x.
  Proof.
    intros Htrack Hsafe Hrun. apply chain_returned in Hrun as (obj & mid & _ & Hborrow).
    exact (valid_borrow _ _ _ _ _ Htrack Hsafe Hborrow).
  Qed.
End Borrow.
