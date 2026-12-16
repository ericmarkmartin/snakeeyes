From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement EffectProgram
  OnError GuardProgram Ledger CacheLedger StageLedger ScopedCall.

(* Extend an existing collection of temporaries with one more possibly
   failing acquisition. A successful step transfers all occurrences to
   the caller in the order chosen by pack. On failure only the previous
   collection exists and must be released, in its previous order. *)
Section Extend.
  Context {W B C D E : Type}.
  Variable pack : B -> C -> D.

  Definition extend (release : B -> option E -> W -> W -> Prop)
      (first : effect W B E) (next : B -> effect W C E) :=
    chain first (λ b,chain (on_error release b (next b)) (λ c,succeed (pack b c))).

  Definition run_extend (drop : B -> option E -> W -> W)
      (f : program W B E) (g : B -> program W C E) :=
    EffectProgram.bind f (λ b,EffectProgram.bind (guard drop b (g b))
      (λ c,ret (pack b c))).

  Lemma extend_ok release drop first next f g :
    (∀ b err s t, release b err s t ↔ t = drop b err s) ->
    implements first f -> (∀ b,implements (next b) (g b)) ->
    implements (extend release first next) (run_extend drop f g).
  Proof.
    intros Hd Hf Hg. apply bind_ok; first done. intros b.
    apply bind_ok; [by apply guard_refine|intros c; apply ret_ok].
  Qed.

  Lemma refines_extend release drop first next f g :
    subrelease release drop -> refines first f -> (∀ b,refines (next b) (g b)) ->
    refines (extend release first next) (extend drop f g).
  Proof.
    intros Hd Hf Hg. apply refines_chain; first done. intros b.
    apply refines_chain; [by apply refines_guard|intros c; apply refines_same].
  Qed.
End Extend.

Section Counting.
  Context {S B C D : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation roots := (gmultiset Id).

  Definition issue {X} (items : X -> roots) (out : api_result X Id) :=
    match out with Returned x => items x | Raised _ => ∅ end.

  Lemma track_single (first : effect S Id Id) f :
    tracks ∅ (issued_roots Some) first f ->
    tracks ∅ (issue (λ x,{[+ x +]})) first f.
  Proof.
    intros Hf. apply (track_post _ _ _ _ _ Hf). intros s [x|e] t _; last done.
    change ((∅ ⊎ {[+ x +]} : roots) = {[+ x +]}). by rewrite left_id.
  Qed.

  Lemma track_extend (pack : B -> C -> D) (old : B -> roots)
      (item : C -> option Id) (all : D -> roots) release drop
      (first : effect S B Id) (next : B -> effect S C Id)
      (f : effect W B Id) (g : B -> effect W C Id) :
    consumes old release drop ->
    tracks ∅ (issue old) first f ->
    (∀ b,tracks ∅ (issued_roots item) (next b) (g b)) ->
    (∀ b c,old b ⊎ issued_roots item (Returned c) = all (pack b c)) ->
    tracks ∅ (issue all) (extend pack release first next) (extend pack drop f g).
  Proof.
    intros Hd Hf Hg Hjoin. apply (track_chain _ (issue old)); [done| |done].
    intros b. apply (track_chain _ (guarded item (old b))).
    - exact (track_guarded item _ _ _ _ _ _ Hd (Hg b)).
    - intros c. apply track_step. apply Hjoin.
    - done.
  Qed.

  Lemma track_scope (items : B -> roots) (item : C -> option Id) release drop
      (first : effect S B Id) (next : B -> effect S C Id)
      (f : effect W B Id) (g : B -> effect W C Id) :
    consumes items release drop ->
    tracks ∅ (issue items) first f ->
    (∀ b,tracks ∅ (issued_roots item) (next b) (g b)) ->
    tracks ∅ (issued_roots item) (scoped first next release) (scoped f g drop).
  Proof.
    intros Hd Hf Hg. apply (track_chain _ (issue items)); [done| |done].
    intros b. exact (track_scoped _ _ _ _ _ _ _ Hd (Hg b)).
  Qed.
End Counting.
