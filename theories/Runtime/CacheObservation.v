From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result EffectProgram ImportCache CacheProgram CacheProfile
  CacheStatus CacheRunner.

(* A callback sees the callback state, not the proof's multiset of
   external roots. Two callers may own unrelated extra occurrences. *)
Section Observation.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Local Notation W := (world S Id).
  Local Notation run A := (EffectProgram.program W A Id).

  Definition independent {A} (f : run A) :=
    ∀ w v, w.1 = v.1 -> (f w).1 = (f v).1 ∧ (f w).2.1 = (f v).2.1.

  Lemma return_independent {A} (x : A) : independent (ret x).
  Proof. by intros w v Hv. Qed.

  Lemma bind_independent {A B} (f : run A) (k : A -> run B) :
    independent f -> (∀ x, independent (k x)) -> independent (EffectProgram.bind f k).
  Proof.
    intros Hf Hk w v Hv. have Hsame := Hf w v Hv. unfold EffectProgram.bind.
    destruct (f w) as [r a],(f v) as [t b]. simpl in Hsame.
    destruct Hsame as [-> Hstate]. destruct t; [by apply Hk|done].
  Qed.

  Lemma cleanup_independent {A} x (f : run A) :
    independent f -> independent (cleanup_with (CacheProgram.released p) x f).
  Proof.
    intros Hf w v Hv. destruct (Hf _ _ Hv) as [Hr Hstate].
    by rewrite /cleanup_with /CacheProgram.released /= Hr Hstate.
  Qed.

  Lemma callback_independent {A B} item (call : A -> S -> api_result B Id * S) save a :
    independent (reply item call save a).
  Proof. intros w v Hv. by rewrite /reply Hv. Qed.

  Lemma maybe_independent get body :
    independent get -> (∀ x, independent (body x)) -> independent (maybe p get body).
  Proof.
    intros Hget Hbody. apply bind_independent; first done.
    intros [x|]; [apply cleanup_independent,Hbody|apply return_independent].
  Qed.

  Lemma read_independent name : independent (read p name).
  Proof. intros w v Hv. by rewrite /read /reply /CacheProgram.released /= Hv. Qed.

  Lemma init_independent name old : independent (initialize p name old).
  Proof.
    apply bind_independent.
    - apply maybe_independent; first apply callback_independent.
      intros spec. apply maybe_independent; [apply callback_independent|intros x; apply callback_independent].
    - intros []; last apply return_independent.
      apply bind_independent; first apply callback_independent.
      intros x. apply cleanup_independent,return_independent.
  Qed.

  Lemma confirm_independent name old : independent (confirm_with p name old).
  Proof.
    have Hstep : independent (again p name old).
    { apply bind_independent; [apply init_independent|intros _; apply read_independent]. }
    intros w v Hv. destruct (Hstep _ _ Hv) as [Hr Hstate].
    rewrite /confirm_with Hr. destruct (again p name old v).1 as [[fresh|]|e].
    - rewrite /finish_with. destruct (same (profile p) fresh old);
        by rewrite /CacheProgram.released /= Hstate.
    - by rewrite /finish_with /CacheProgram.released /= Hstate.
    - by rewrite /finish_with /trimmed /CacheProgram.released /= Hstate.
  Qed.

  Lemma get_independent name : independent (get p name).
  Proof.
    apply bind_independent; first apply read_independent.
    intros [x|]; last apply return_independent.
    destruct (same (profile p) x (null_object p));
      [apply return_independent|apply confirm_independent].
  Qed.

  Lemma classify_independent name : independent (classify p name).
  Proof.
    intros w v Hv. destruct (get_independent name _ _ Hv) as [Hr Hstate].
    rewrite /classify Hr. destruct (get p name v).1 as [[x|]|e]; try done.
    by rewrite /CacheProgram.released /= Hstate.
  Qed.

  Local Definition no_roots : gmultiset Id := ∅.
  Definition observation name s :=
    let r := classify p name (s,no_roots) in (r.1,r.2.1).

  Theorem observation_exact name s rs out after :
    status_trace (profile p) name (s,rs) out after <->
      out = (observation name s).1 ∧ after = ((observation name s).2,rs).
  Proof.
    rewrite classify_ok /observation.
    destruct (classify_independent name (s,rs) (s,no_roots) eq_refl) as [Ht Hs].
    have Hrs := classify_balanced p name (s,rs).
    rewrite Ht (surjective_pairing (classify p name (s,rs)).2) Hs Hrs. reflexivity.
  Qed.
End Observation.
