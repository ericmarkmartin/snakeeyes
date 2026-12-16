From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Modules Weakrefs WeakStorage
  ImportCache CacheBorrow WeakHandoff CacheWeakGraph.

(* A small profile for the interval AFTER the reentrant mapping write.
   An external decision records which ordinary objects expire on loss
   of their last temporary owner. Weakrefs remain registered. This
   profile has no further callbacks on the release path. The graph
   proofs separately justify the decision with ownership and edges. *)
Section Release.
  Context `{Countable Id}.
  Variable dies : weak_world Id -> Id -> bool.
  Implicit Types (w : weak_world Id) (ref obj : Id).

  Definition settle w obj :=
    match links w !! obj with
    | Some _ => w
    | None => if dies w obj then expire w obj else w
    end.

  Lemma settle_link w ref obj :
    bare_link w ref obj -> settle w ref = w.
  Proof. intros [Hl _]. by rewrite /settle Hl. Qed.

  Lemma settle_preserves w ref obj :
    bare_link w ref obj -> bare_link (settle w obj) ref obj.
  Proof.
    intros Hb. unfold settle. destruct (links w !! obj) as [info|] eqn:Hobj; first done.
    destruct (dies w obj); last done.
    destruct Hb as [Hl (d & Hd & Hcb)].
    have Hne : obj ≠ ref by intros Heq; subst obj; rewrite Hobj in Hl.
    split; first done. exists d. split; last done.
    by rewrite /object_at /= lookup_insert_ne.
  Qed.

  Lemma settle_survived w obj :
    live (weak_heap (settle w obj)) obj -> settle w obj = w.
  Proof.
    unfold settle. destruct (links w !! obj); first done.
    destruct (dies w obj); last done. intros [d Hd].
    by rewrite /object_at /= lookup_insert_eq in Hd.
  Qed.

  Context {E P : Type}.
  Variable hooks : weak_hooks Id E.
  Variable m : cache (weak_world Id) Id P E.
  Hypothesis Hweak : weak_ops m = stored_weak hooks.

  Definition follows :=
    ∀ w obj after, release_value (module_ops m) obj None w after <-> after = settle w obj.

  Hypothesis Hrelease : follows.

  Lemma settled_tracks : tracks m.
  Proof.
    apply (tracks_stored hooks m Hweak).
    intros w made seen ref obj Hmake Hdrop Hb. apply Hrelease in Hdrop as ->.
    by apply settle_preserves.
  Qed.

  (* Both reuse and fresh allocation preserve the target's identity.
     Require the same ownership decision across those two choices. *)
  Definition stable_decision w obj :=
    ∀ ref made,
      make_weak (stored_weak hooks) WeakRef obj None w (Returned ref) made ->
      dies made obj = dies w obj.

  Lemma settled_observation w obj result closed :
    links w !! obj = None -> stable_decision w obj ->
    observed m obj w result closed ->
    result = (if dies w obj then None else Some obj) ∧
    weak_target (weak_heap closed) obj = result.
  Proof.
    intros Hordinary Hstable (ref & seen & (made & Hmake & Hdrop) & Hview & Hr).
    rewrite Hweak in Hmake Hview.
    have Hb := link_created hooks _ _ _ _ Hmake.
    have [Hplain Hlive] := creation_plain hooks _ _ _ _ Hordinary Hmake.
    apply Hrelease in Hdrop. subst seen.
    have Hsafe := settle_preserves _ _ _ Hb.
    apply Hrelease in Hr. rewrite (settle_link _ _ _ Hsafe) in Hr. subst closed.
    change (inspect_weak (settle made obj) ref = Some (WeakEntry WeakRef result None)) in Hview.
    rewrite (bare_view _ _ _ Hsafe) in Hview. injection Hview as <-.
    split; last done. rewrite /settle Hplain (Hstable _ _ Hmake).
    destruct (dies w obj); last by apply weak_target_exact.
    by rewrite /weak_target /= lookup_insert_eq.
  Qed.

  (* A successful lock forces the first drop to leave the graph
     unchanged. Closing this weak root preserves it too. The final
     strong drop then sees the same decision as the first one. *)
  Theorem settled_retained : retained m (λ w obj, live (weak_heap w) obj).
  Proof.
    intros obj w closed after (ref & seen & (made & Hmake & Hdrop) & Hview & Hr) Hlast.
    rewrite Hweak in Hmake Hview.
    apply Hrelease in Hdrop. subst seen.
    have Hlive := inspected_live (settle made obj) ref _ obj Hview eq_refl.
    have Hkeep := settle_survived _ _ Hlive.
    have Hbare := link_created hooks _ _ _ _ Hmake.
    apply Hrelease in Hr. apply Hrelease in Hlast.
    subst after closed. by rewrite Hkeep (settle_link _ _ _ Hbare).
  Qed.

  Corollary settled_add name w obj after :
    add_module m name w (Returned obj) after -> live (weak_heap after) obj.
  Proof.
    exact (valid_add m (λ s x, live (weak_heap s) x) name w obj after
      settled_tracks settled_retained).
  Qed.
End Release.
