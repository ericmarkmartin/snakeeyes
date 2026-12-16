From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Modules ImportCache
  CacheStatus CacheConfirmation RelativeNames ImportLevel DirectImport CacheProgram
  CacheRunner CachePair CachePlain CacheLedger ImportSurface ImportLedger Accounted
  EffectProgram GuardProgram.

Section Runner.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation p := (cache_ops c).
  Local Notation chars := (spelling c).
  Local Notation m := (public c).
  Local Notation reg := (plain p chars).
  Local Notation drop := (release_value (module_ops reg)).
  Local Notation dispose := (CacheProgram.dispose p).
  Local Notation next := EffectProgram.bind.
  Local Notation code A := (EffectProgram.program S A Id).

  Definition both (a : Id * Id) err s := dispose a.2 err (dispose a.1 err s).

  Lemma both_ok a err s t : drop_pair drop a err s t ↔ t = both a err s.
  Proof.
    split.
    - intros (u & -> & v & -> & ->). done.
    - intros ->. exists (dispose a.1 err s). split; first done. by exists (both a err s).
  Qed.

  Definition run_loader key : code Id :=
    guard dispose key (next (notify c key) (λ _,fetch c key)).

  Lemma loader_ok key : implements (load m key) (run_loader key).
  Proof.
    apply guard_ok. apply bind_ok; [apply related_ok|intros []; apply related_ok].
  Qed.

  (* Reuse the complete lookup and initialization runners. In contrast
     to the cache API, the import owns a name temporary that must be
     released before the first hit on an exceptional recheck. *)
  Definition run_review key old :=
    next (guard both (key,old) (project (again p key old)))
      (λ hit,project (finish_with p old (Returned hit))).

  Lemma review_ok key old :
    implements (review m key old) (run_review key old).
  Proof.
    apply bind_ok.
    - apply guard_refine; first apply both_ok.
      intros s. exact (repeat_plain p chars key old s ∅).
    - intros hit s out t. rewrite recheck_exact.
      exact (finish_plain p chars old (Returned hit) s ∅ out t).
  Qed.

  Definition run_reload key old :=
    next (run_review key old) (λ hit,
      match hit with Some x => ret x | None => run_loader key end).

  Lemma reload_ok key old :
    implements (confirm_or_load m key old) (run_reload key old).
  Proof.
    have Hr : implements (chain (review m key old) (retry m key)) (run_reload key old).
    { apply bind_ok; first apply review_ok. intros [x|]; [apply ret_ok|apply loader_ok]. }
    intros s out t. rewrite review_exact. apply Hr.
  Qed.

  Definition run_obtain key :=
    next (guard dispose key (project (read p key))) (λ hit,
      match hit with
      | None => run_loader key
      | Some x => match same reg x (null_object p) with
        | left _ => next (cleanup_with dispose x (ret tt)) (λ _,run_loader key)
        | right _ => run_reload key x
        end
      end).

  Lemma obtain_ok key :
    implements (obtain m key) (run_obtain key).
  Proof.
    apply bind_ok.
    - apply guard_ok. intros s. exact (find_plain p chars key s ∅).
    - intros [x|]; last apply loader_ok.
      change (same _ x _) with (same reg x (null_object p)).
      destruct (same reg x (null_object p)); last apply reload_ok.
      apply bind_ok; [apply cleanup_ok,ret_ok|intros []; apply loader_ok].
  Qed.

  Definition finish key : code Id :=
    next (run_obtain key) (λ x,cleanup_with both (key,x) (ret x)).

  Lemma finish_ok key : implements (select m key succeed) (finish key).
  Proof.
    apply bind_ok; first apply obtain_ok.
    intros x s. apply (cleanup_at (succeed x) _ _ _ _ _ _ (ret_ok x s)).
    exact (both_ok (key,x) None s).
  Qed.

  Definition run_import key : code Id := λ s,
    match finish key s with
    | (Raised e,t) => (Raised e,prune p e t)
    | success => success
    end.

  Theorem import_ok key : implements (direct_step m key) (run_import key).
  Proof.
    intros s out last. unfold direct_step, with_copy, ImportLevel.trimmed.
    have Hr : effect_at (chain (succeed key) (λ abs,select m abs succeed)) s
      (finish key s).1 (finish key s).2.
    { exact (chain_success_at _ _ _ _ _ _ _ (ret_ok key s) (finish_ok key s)). }
    unfold run_import. destruct (finish key s) as [[x|e] mid]; simpl in Hr; split.
    - intros (t & Hcall & Hlast). apply Hr in Hcall as [-> ->]. done.
    - intros [-> ->]. exists mid. split; [by apply Hr|done].
    - intros (t & Hcall & Hlast). apply Hr in Hcall as [-> ->]. done.
    - intros [-> ->]. exists mid. split; [by apply Hr|done].
  Qed.

  Corollary direct_at key name s :
    chars s key = Some name -> name ≠ [] -> first_part name = None ->
    effect_at (import_object m (Some key) None None None 0) s
      (run_import key s).1 (run_import key s).2.
  Proof.
    intros Hchars Hne Hdot r t.
    rewrite (direct_exact m key name None None s r t Hchars Hne Hdot). apply import_ok.
  Qed.

  (* The executable callback-only runner also implements the view
     with explicit reference increments and arbitrary framed owners. *)
  Corollary accounted_import key :
    accounted None Some (with_copy (counted c) retain key) (run_import key).
  Proof.
    intros s rs out [t ts]. change (register rs None) with rs.
    pose proof (track_direct c key s rs out t ts) as Hstep.
    rewrite right_id frame_register import_ok in Hstep. rewrite Hstep. split.
    - by intros [[-> ->] ->].
    - by intros [-> [= -> ->]].
  Qed.
End Runner.
