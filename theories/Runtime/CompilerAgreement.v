From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectRefinement
  Compilation CompilerStages CodeCertificate CompilerProgram CompilerModes.

Section Agreement.
  Context {S A Id T : Type}.
  Variable c : callbacks S Id T.
  Variable m : compiler S A Id Id T.
  Local Notation p k := (CompilerProgram.public (select c k)).
  Local Notation target := (CompilerModes.project m).

  Record stages := {
    known : ∀ k,compatible (p (Some k)) (CompilerStages.project m k);
    code_fields : ∀ k,k ≠ Signature -> fields (p (Some k)) (certificate m);
    unknown : ∀ s e t,reported (invalid c) s e t -> bad_start m s e t
  }.

  Lemma fields_all k : stages -> fields (p (Some k)) (certificate m).
  Proof.
    intros Hst. destruct k; try by apply (code_fields Hst).
    apply no_output,rejected_signature.
  Qed.

  (* Filename decoding and retirement are shared with every known
     start mode. The rejected start precedes any arena effects. *)
  Lemma unrecognized a :
    stages -> refines (CompilerModes.public c None a) (target None a).
  Proof.
    intros Hst s out t (first & u & Hfile & Hrest).
    have Hservice := known Hst ModuleInput.
    exists first,u. split; first exact (path_ok _ _ Hservice _ s first u Hfile).
    destruct first as [path|e]; last done.
    destruct Hrest as (mid & ([ticket|err] & v & Hcheck & Hfail) & Hdrop).
    - destruct Hcheck as [H _]. discriminate.
    - destruct Hfail as [-> ->]. split; last done. exists v. split.
      + exists err. split; first done. apply (unknown Hst).
        destruct Hcheck as [He Hv]. split; [by injection He|exact Hv].
      + exact (drop_ok _ _ Hservice path (Some err) v t Hdrop).
  Qed.

  Theorem specialize kind a :
    stages -> refines (CompilerModes.public c kind a) (target kind a).
  Proof.
    intros Hst. destruct kind as [k|]; last by apply unrecognized.
    exact (CompilerStages.specialize m k _ a (known Hst k) (fields_all k Hst)).
  Qed.
End Agreement.

Theorem correct {S A T : Type} `{Countable Id}
    (c : callbacks S Id T) (m : compiler S A Id Id T) kind source filename s out t :
  stages c m -> CompilerModes.run c kind (source,filename) s = (out,t) ->
  Compilation.compile m source filename kind s out t.
Proof.
  intros Hfit Hrun. apply (specialize c m kind (source,filename) Hfit).
  apply (CompilerProgram.run_ok _ _ s). unfold CompilerModes.run in Hrun. by rewrite Hrun.
Qed.
