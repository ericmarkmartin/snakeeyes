From Stdlib Require Import List Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BuildValue.

(* The auxiliary tuple in do_ignore decides when a successful result
   gets released. Failure of that allocation may replace the pending
   error. Failure of a remaining unit cannot replace it. *)
Definition buffered {E : Type} (fault : option E) :=
  match fault with None => true | Some _ => false end.
Definition active {E : Type} (e : E) (fault : option E) :=
  match fault with None => e | Some other => other end.

Section Drain.
  Context {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Local Notation task := (effect W O E).

  (* Installing the saved error can drop a secondary error. The
     secondary error's finalizer sees the saved one already installed. *)
  Definition restore (saved : E) (previous : option E) (w after : W) :=
    match previous with
    | Some child => replace child saved w after
    | None => after = w
    end.

  (* Each remaining task runs with a clear exception indicator. The
     successful values held in the scratch tuple are kept newest first.
     A failed task leaves a hole, which has no reference to release. *)
  Fixpoint walk (jobs : list task) (keep : bool) (saved : E)
      (held : list O) (w after : W) : Prop :=
    match jobs with
    | [] => dispose m held saved w after
    | make :: more =>
        exists out mid ready, make w out mid /\ restore saved (pending out) mid ready /\
          match out with
          | Raised _ => walk more keep saved held ready after
          | Returned x =>
              if keep then walk more true saved (x :: held) ready after
              else exists next, release m x (Some saved) ready next /\
                   walk more false saved held next after
          end
    end.

  Definition discard (jobs : list task) (original : E) (w : W) (e : E) (after : W) :=
    exists fault start, scratch m (length jobs) w original fault start /\
       e = active original fault /\ walk jobs (buffered fault) e [] start after.

  Lemma empty original w e after :
    discard [] original w e after <->
    exists fault, scratch m 0 w original fault after /\ e = active original fault.
  Proof.
    split.
    - intros (fault & start & Hs & -> & Heq). change (after = start) in Heq. subst start. by exists fault.
    - intros (fault & Hs & ->). by exists fault,after.
  Qed.

  Lemma later_failure job more keep saved held w after child mid :
    job w (Raised child) mid ->
    (exists next, replace child saved mid next /\ walk more keep saved held next after) ->
    walk (job :: more) keep saved held w after.
  Proof.
    intros Hjob (next & Hdrop & Hrest). by exists (Raised child),mid,next.
  Qed.

  Definition transfers (xs : list O) : list task := succeed <$> xs.

  Theorem transferred xs keep saved held w after :
    walk (transfers xs) keep saved held w after <->
    dispose m ((if keep then rev xs else xs) ++ held) saved w after.
  Proof.
    revert held w. induction xs as [|x xs IH]; intros held w.
    - by destruct keep.
    - split.
      + intros (out & mid & ready & [-> ->] & Hrestore & H).
        change (ready = w) in Hrestore. subst ready.
        destruct keep.
        * change (dispose m ((rev xs ++ [x]) ++ held) saved w after).
          rewrite -app_assoc. exact (proj1 (IH _ _) H).
        * destruct H as (next & Hx & H). exists next. split; first done.
          exact (proj1 (IH _ _) H).
      + intros H. exists (Returned x),w,w. split; first done. split; first done.
        destruct keep.
        * change (dispose m ((rev xs ++ [x]) ++ held) saved w after) in H.
          rewrite -app_assoc in H. exact (proj2 (IH (x :: held) w) H).
        * destruct H as (next & Hx & H). exists next. split; first done.
          exact (proj2 (IH held next) H).
  Qed.

  Definition moved (xs : list O) := (λ x, (Transfer,x)) <$> xs.

  Lemma moved_inputs xs : inputs Transfer (moved xs) = xs.
  Proof. induction xs as [|x xs IH]; first done. exact (f_equal (cons x) IH). Qed.

  (* Recover the original object-only contract on an arbitrary number
     of transferred roots. In particular aliases stay repeated. *)
  Theorem moved_equiv xs w original e after :
    discard (transfers xs) original w e after <->
    ignore_arguments m (moved xs) w original e after.
  Proof.
    rewrite /discard /ignore_arguments moved_inputs.
    have Hl : length (transfers xs) = length (moved xs) by rewrite /transfers /moved !length_fmap.
    rewrite Hl. split.
    - intros (fault & start & Hs & He & Hwalk).
      exists fault,start. split; first done.
      apply transferred in Hwalk. rewrite app_nil_r in Hwalk. by destruct fault.
    - intros (fault & start & Hs & Hignore).
      exists fault,start. split; first done. rewrite transferred app_nil_r.
      by destruct fault.
  Qed.
End Drain.
