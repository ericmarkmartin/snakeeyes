From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram OnError Text Modules
  ImportCache CacheStatus CacheConfirmation RelativeNames ImportLevel DirectImport
  CacheProgram CacheProfile CachePlain Ledger CacheLedger ImportSurface.

Section Counting.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation p := (cache_ops c).
  Local Notation chars := (spelling c).
  Local Notation W := (world S Id).
  Local Notation pub := (public c).
  Local Notation inst := (counted c).
  Local Notation m := (plain p chars).
  Local Notation mc := (profile p).
  Local Notation drop := (release_value (module_ops m)).
  Local Notation release := (release_value (module_ops mc)).
  Local Notation incoming := (issued_roots Some).
  Local Notation held key := (guarded Some {[+ key +]}).
  Local Notation hit key := (guarded id {[+ key +]}).
  Local Notation objects a := ({[+ a.1 +]} ⊎ {[+ a.2 +]}).

  Lemma consume_pair :
    consumes (λ a,objects a) (drop_pair drop) (drop_pair release).
  Proof.
    intros [x y] err s rs t ts.
    pose proof (consume_all _ _ _ (consume_one p chars) [x;y] err s rs t ts) as Hboth.
    rewrite /= right_id in Hboth. exact Hboth.
  Qed.

  Lemma track_load key :
    tracks {[+ key +]} (held key) (load pub key) (load inst key).
  Proof.
    unfold load. apply (track_guarded Some _ _ _ _ _ _ (consume_one p chars)).
    apply (track_chain _ (issued_roots (λ _:unit,None))).
    - exact (track_answer (λ _,None) (notify c) key).
    - intros []. exact (track_answer Some (fetch c) key).
    - done.
  Qed.

  Lemma track_review key old :
    tracks ({[+ key +]} ⊎ {[+ old +]}) (hit key)
      (review pub key old) (review inst key old).
  Proof.
    apply (track_chain _ (guarded id ({[+ key +]} ⊎ {[+ old +]}))).
    - exact (track_guarded id _ _ _ (key,old) _ _ consume_pair (track_again p chars key old)).
    - intros seen.
      change (guarded id _ (Returned seen)) with
        (({[+ key +]} ⊎ {[+ old +]}) ⊎ issued_roots id (Returned seen)).
      rewrite -assoc.
      apply (track_post _ _ _ _ _
        (track_frame {[+ key +]} _ _ _ _ (track_recheck p chars old seen))).
      intros s [v|e] t Hcheck; first done.
      by exfalso; apply (recheck_no_error _ _ _ _ _ _ Hcheck).
    - done.
  Qed.

  Lemma track_reload key old :
    tracks ({[+ key +]} ⊎ {[+ old +]}) (held key)
      (confirm_or_load pub key old) (confirm_or_load inst key old).
  Proof.
    have Hchain : tracks ({[+ key +]} ⊎ {[+ old +]}) (held key)
      (chain (review pub key old) (retry pub key))
      (chain (review inst key old) (retry inst key)).
    { apply (track_chain _ (hit key)); [apply track_review| |done].
      intros [x|]; first by apply track_step.
      change (guarded id _ (Returned None)) with ({[+ key +]} ⊎ ∅ : gmultiset Id).
      rewrite right_id. apply track_load. }
    intros s rs out t ts. by rewrite !review_exact Hchain.
  Qed.

  Local Lemma one_root {A} (x : Id) (u : A) :
    issued_roots (λ _,Some x) (Returned u) = {[+ x +]}.
  Proof. simpl. multiset_solver. Qed.
  Local Lemma single (x : Id) : incoming (Returned x) = {[+ x +]}.
  Proof. simpl. multiset_solver. Qed.

  Lemma track_acquire key :
    tracks {[+ key +]} (held key) (obtain pub key) (obtain inst key).
  Proof.
    apply (track_chain _ (hit key)).
    - exact (track_guarded id _ _ _ key _ _ (consume_one p chars) (track_find p chars key)).
    - intros [x|].
      + change (same _ x _) with (same m x (none_value (module_ops m))).
        destruct (same m x (none_value (module_ops m))).
        * apply (track_chain _ (issued_roots (λ _ : unit,Some key))).
          -- apply (track_cleanup _ _ _ _ _ _ _ _ (consume_one p chars)), track_step.
             simpl. multiset_solver.
          -- intros []. rewrite one_root. exact (track_load key).
          -- done.
        * change (hit key (Returned (Some x))) with
            ({[+ key +]} ⊎ (∅ ⊎ {[+ x +]}) : gmultiset Id).
          rewrite left_id. exact (track_reload key x).
      + change (guarded id _ (Returned None)) with ({[+ key +]} ⊎ ∅ : gmultiset Id).
        rewrite right_id. apply track_load.
    - done.
  Qed.

  Lemma track_retain (x : Id) :
    tracks ∅ incoming (@succeed S Id Id x) (retain x).
  Proof.
    exact (track_answer Some (λ x s,(Returned x,s)) x).
  Qed.

  Lemma track_choice key :
    tracks {[+ key +]} incoming (select pub key succeed) (select inst key retain).
  Proof.
    apply (track_chain _ (held key)); [apply track_acquire| |done].
    intros x. change (held key (Returned x)) with ({[+ key +]} ⊎ incoming (Returned x)).
    rewrite single. apply (track_cleanup _ _ _ (key,x) _ _ _ _ consume_pair).
    pose proof (track_frame (objects (key,x)) _ _ _ _ (track_retain x)) as Hheld.
    rewrite right_id in Hheld.
    apply (track_post _ _ _ _ _ Hheld); intros. multiset_solver.
  Qed.

  (* Frame trimming runs last without a change to the ledger. *)
  Lemma track_direct key :
    tracks ∅ incoming (direct_step pub key) (with_copy inst retain key).
  Proof.
    have Hchain : tracks ∅ incoming
      (chain (succeed key) (λ abs,select pub abs succeed))
      (chain (retain key) (λ abs,select inst abs retain)).
    { apply (track_chain _ incoming); [apply track_retain|intros x; rewrite single; apply track_choice|done]. }
    intros s rs out t ts. unfold direct_step, with_copy, ImportLevel.trimmed. split.
    - intros ([u us] & Hrun & Htrim). apply Hchain in Hrun as [Hrun ->].
      destruct out as [x|e]; injection Htrim as -> ->; split; try done; by exists u.
    - intros [(u & Hrun & Htrim) ->].
      exists (u,rs ⊎ incoming out). split; first by apply Hchain.
      destruct out as [x|e]; by rewrite Htrim.
  Qed.

  Theorem public_iff key name s rs out t ts :
    chars s key = Some name -> name ≠ [] -> first_part name = None ->
    with_copy inst retain key (s,rs) out (t,ts) ↔
      import_object pub (Some key) None None None 0 s out t ∧
      ts = register rs (issued Some out).
  Proof.
    intros Hname Hne Hdot.
    pose proof (track_direct key s rs out t ts) as Hstep.
    rewrite right_id frame_register in Hstep.
    by rewrite (direct_exact pub key name None None s out t Hname Hne Hdot).
  Qed.
End Counting.
