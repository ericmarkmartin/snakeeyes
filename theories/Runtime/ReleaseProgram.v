From Stdlib Require Import List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram OnError GuardProgram.

(* The callback sees the same indicator at each step and the world left
   by all earlier releases. Duplicate occurrences are not collapsed. *)
Section Release.
  Context {W A O E : Type}.
  Variable drop : O -> option E -> W -> W.

  Definition drain (xs : list O) (err : option E) (w : W) :=
    fold_left (fun s x => drop x err s) xs w.

  Lemma ordered xs err w last :
    release_all (released drop) xs err w last <-> last = drain xs err w.
  Proof.
    revert w. induction xs as [|x rest IH]; intros w; first done.
    split.
    - intros (mid & -> & Hrest). by apply IH.
    - intros Hlast. exists (drop x err w). split; first done. by apply IH.
  Qed.

  Lemma guard_all xs step (f : program W A E) :
    implements step f ->
    implements (on_error (release_all (released drop)) xs step) (guard drain xs f).
  Proof. apply guard_refine. apply ordered. Qed.

  Lemma cleanup_all xs step (f : program W A E) :
    implements step f ->
    implements (cleanup (release_all (released drop)) xs step) (cleanup_with drain xs f).
  Proof.
    intros Hf w. exact (cleanup_at _ _ _ _ _ _ _ (Hf w) (ordered xs _ _)).
  Qed.
End Release.
