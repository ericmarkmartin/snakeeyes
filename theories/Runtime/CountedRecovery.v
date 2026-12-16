From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram CacheProgram
  Ledger CacheLedger FailureLedger PreserveError.

Section Recovery.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation none := (λ _ : unit,@None Id).

  (* A saved exception moves from the indicator to the ordinary
     multiset. An independent occurrence of the same object may
     become pending during cleanup. *)
  Definition save old (w u : W) :=
    u = (w.1,w.2 ⊎ {[+ old +]}).

  Definition finish (merge : Id -> Id -> S -> Id -> S -> Prop) old err (w : W) e (u : W) :=
    restore merge old err w.1 e u.1 ∧ u.2 = w.2 ∖ {[+ old +]}.

  Theorem track_recovery cleanup call merge :
    tracks ∅ (issued_roots none) cleanup call ->
    preserves (recovering cleanup merge) (preserve save call (finish merge)).
  Proof.
    intros Hcall old s rs e t more. unfold preserve,recovering,save.
    split.
    - intros (u & out & [v vs] & -> & Hrun & Hfinish).
      pose proof (Hcall s (rs ⊎ {[+ old +]}) out v vs) as Hstep. rewrite right_id in Hstep.
      apply Hstep in Hrun as [Hplain ->].
      destruct Hfinish as [Hmerge Hroots]. split.
      + by exists s,out,v.
      + cbn in Hroots. destruct out; simpl in Hroots; multiset_solver.
    - intros [(u & out & v & -> & Hrun & Hmerge) ->].
      exists (s,rs ⊎ {[+ old +]}),out,(v,rs ⊎ {[+ old +]}). split; first done.
      split.
      + pose proof (Hcall s (rs ⊎ {[+ old +]}) out v (rs ⊎ {[+ old +]})) as Hstep.
        rewrite right_id in Hstep. apply Hstep. split; first done.
        destruct out; simpl; multiset_solver.
      + split; first done. simpl. multiset_solver.
  Qed.

  Definition report (merge : Id -> Id -> S -> Id * S) old other :=
    reported (merge old other).

  Lemma reply_ok (merge : Id -> Id -> S -> Id * S) old err s :
    restore (report merge) old err s (resume merge old err s).1 (resume merge old err s).2.
  Proof. by destruct err. Qed.
End Recovery.
