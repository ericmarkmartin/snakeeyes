From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  CacheProgram Ledger CacheLedger.

(* A successful first call leaves the output cell alone. A failed
   call gives its exception to the caller before a second call. The
   second result, including a second exception, is propagated as is. *)
Section Retry.
  Context {W A E : Type}.
  Variable first : effect W A E.
  Variable transfer : E -> W -> W -> Prop.
  Variable second : E -> effect W A E.

  Definition retry (saved : option E) : effect W A E :=
    match saved with
    | None => λ s out t, (∃ x,out = Returned x) ∧ first s out t
    | Some e => λ s out t, ∃ mid fresh,
        first s (Raised e) mid ∧ transfer e mid fresh ∧ second e fresh out t
    end.

  Lemma success_at s y t : effect_at first s (Returned y) t ->
    ∀ saved r u, retry saved s r u ↔ saved = None ∧ r = Returned y ∧ u = t.
  Proof.
    intros Hfirst [e|] r u; simpl.
    - split; last by intros [Hbad _]. intros (m & f & Hbad & _).
      by apply Hfirst in Hbad as [Hbad _].
    - rewrite Hfirst. split; first by intros [_ H].
      intros [_ [-> ->]]. split; first by exists y. done.
  Qed.

  Lemma retry_at s e mid fresh out t :
    effect_at first s (Raised e) mid ->
    (∀ u,transfer e mid u ↔ u = fresh) ->
    effect_at (second e) fresh out t ->
    ∀ saved r u,retry saved s r u ↔ saved = Some e ∧ r = out ∧ u = t.
  Proof.
    intros Hfirst Hmove Hsecond [x|] r u; simpl.
    - split.
      + intros (m & f & Hm & Hf & Hrun). apply Hfirst in Hm as [[= ->] ->].
        apply Hmove in Hf as ->. split; first done. by apply Hsecond.
      + intros [[= ->] Hr]. exists mid,fresh. split; first by apply Hfirst.
        split; [by apply Hmove|by apply Hsecond].
    - split; last by intros [Hbad _]. intros [[z ->] Hbad]. by apply Hfirst in Hbad as [Hbad _].
  Qed.
End Retry.

Section Run.
  Context {S A E : Type}.
  Definition keep (_ : E) (s t : S) := t = s.
  Variable f : EffectProgram.program S A E.
  Variable g : E -> EffectProgram.program S A E.
  Definition run (s : S) :=
    match f s with
    | (Returned x,t) => (None,Returned x,t)
    | (Raised e,t) => (Some e,(g e t).1,(g e t).2)
    end.

  Lemma exact first second :
    implements first f -> (∀ e,implements (second e) (g e)) ->
    ∀ s old out t,run s = (old,out,t) ->
      ∀ saved r u, retry first keep second saved s r u ↔ saved = old ∧ r = out ∧ u = t.
  Proof.
    intros Hf Hg s old out t. specialize (Hf s). unfold run.
    destruct (f s) as [[x|e] m]; intros [= <- <- <-].
    - by apply success_at.
    - exact (retry_at first keep second s e m m _ _ Hf (λ _,iff_refl _) (Hg e m)).
  Qed.
End Run.

Section Account.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation issue := (issued_roots (@Some Id)).
  Definition move (e : Id) (w u : W) := u = (w.1,register w.2 (Some e)).
  Definition gained old r := register (issue r) old.

  Variable first : effect S Id Id.
  Variable second : Id -> effect S Id Id.
  Variable call : effect W Id Id.
  Variable again : Id -> effect W Id Id.
  Hypothesis Hfirst : tracks ∅ issue first call.
  Hypothesis Hsecond : ∀ e,tracks ∅ issue (second e) (again e).

  (* An exception saved from the first call is an ordinary reference
     even when the second call raises that same instance again. *)
  Theorem track saved :
    tracks ∅ (gained saved) (retry first keep second saved) (retry call move again saved).
  Proof.
    destruct saved as [e|].
    - intros s rs r t ts. split.
      + intros ([m ms] & fresh & Hm & -> & Hnext). apply Hfirst in Hm as [Hm ->].
        simpl in Hnext. rewrite /issued_roots /= !right_id in Hnext.
        pose proof (Hsecond e m (rs ⊎ {[+ e +]}) r t ts) as H2. rewrite right_id in H2.
        apply H2 in Hnext as [Hresult ->]. split; last by unfold gained; simpl; multiset_solver.
        exists m,m. done.
      + intros [(m & fresh & Hm & -> & Hnext) ->].
        exists (m,rs),(m,rs ⊎ {[+ e +]}). split.
        { apply Hfirst. split; first done. simpl. by rewrite right_id. }
        split; first done. pose proof (Hsecond e m (rs ⊎ {[+ e +]}) r t
          ((rs ⊎ {[+ e +]}) ⊎ issue r)) as H2. rewrite right_id in H2.
        unfold gained. simpl. replace (rs ⊎ (issue r ⊎ {[+ e +]}))
          with ((rs ⊎ {[+ e +]}) ⊎ issue r) by multiset_solver. by apply H2.
    - intros s rs r t ts. simpl. rewrite Hfirst. tauto.
  Qed.

  Lemma register_both rs saved out :
    rs ⊎ gained saved out = register (register rs saved) (issued Some out).
  Proof.
    rewrite -(frame_register Some). unfold gained.
    destruct saved; simpl; multiset_solver.
  Qed.

  Theorem counted_exact f g s rs old out t :
    implements first f -> (∀ e,implements (second e) (g e)) ->
    run f g s = (old,out,t) -> ∀ saved r u,
    retry call move again saved (s,rs) r u ↔
    saved = old ∧ r = out ∧ u = (t,register (register rs old) (issued Some out)).
  Proof.
    intros Hf Hg Hrun saved r [u us]. pose proof (track saved s rs r u us) as Hledger.
    rewrite right_id register_both (exact f g first second Hf Hg _ _ _ _ Hrun) in Hledger.
    rewrite Hledger. split.
    - by intros [[-> [-> ->]] ->].
    - by intros [-> [-> [= -> ->]]].
  Qed.
End Account.
