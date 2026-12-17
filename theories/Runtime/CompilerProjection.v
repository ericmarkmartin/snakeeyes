From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectProjection
  CompilerStages CompilerProgram.

Section Projection.
  Context {W S T O : Type}.
  Variable view : W -> S.
  Variable c : callbacks W O T.
  Variable base : callbacks S O T.
  Local Notation fits := (projects view).

  Record projection := {
    path : ∀ raw,fits (decode_file c raw) (decode_file base raw);
    retire : ∀ x err w,view (release c x err w) = release base x err (view w);
    arena : fits (reserve c) (reserve base);
    free : ∀ x err w,view (recycle c x err w) = recycle base x err (view w);
    audit : ∀ a,fits (report c a) (report base a);
    parser : ∀ a,fits (parse_tree c a) (parse_tree base a);
    code : ∀ a,fits (produce c a) (produce base a)
  }.
  Hypothesis H : projection.

  Lemma generated a :
    fits (CompilerProgram.generate c a) (CompilerProgram.generate base a).
  Proof.
    apply project_bind; first apply (audit H). intros [].
    apply project_bind; [apply (parser H)|intros tree;apply (code H)].
  Qed.

  Lemma inside a :
    fits (CompilerProgram.inside c a) (CompilerProgram.inside base a).
  Proof. apply project_scoped; [apply (arena H)|intros [];apply generated|apply (free H)]. Qed.

  Lemma with_file raw x :
    fits (CompilerProgram.with_file c raw x) (CompilerProgram.with_file base raw x).
  Proof. apply project_cleanup; [apply inside|apply (retire H)]. Qed.

  Lemma run a : fits (CompilerProgram.run c a) (CompilerProgram.run base a).
  Proof. apply project_bind; [apply (path H)|apply with_file]. Qed.

  (* Project both the post-decode state and the post-cleanup state.
     A callback need not leave unrelated fields of W untouched. *)
  Theorem certificate (cert : W -> O -> O -> W -> Prop) proof :
    CompilerStages.fields (public base) proof ->
    (∀ u x co t,proof (view u) x co (view t) -> cert u x co t) ->
    CompilerStages.fields (public c) cert.
  Proof.
    intros Hproof Hlift. apply CompilerProgram.fields_ok.
    intros a s x u co t Hd Hg. apply Hlift. apply (Hproof a (view s)).
    - have Hread := observed _ _ _ _ _ _ (path H a.2) Hd.
      change (related (decode_file base a.2) (view s) (Returned x) (view u)).
      by rewrite /related Hread.
    - apply (CompilerProgram.file_ok base a.1 x (view u)).
      by rewrite (observed _ _ _ _ _ _ (with_file a.1 x) Hg).
  Qed.
End Projection.
