From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects FrameScopes Evaluation
  VectorArguments ProductDrop ExtendLoan ExtendLaw ScopedCall OnError.

(* PyEval_EvalCodeEx builds its keyword tuple before reserving pointer
   storage. Even when the allocation returns NULL the unfilled names
   tuple still needs releasing. A live vector must outlast that release. *)
Record profile (W O E : Type) := {
  create : nat -> effect W O E;
  reserve : nat -> W -> bool -> W -> Prop;
  populate : O -> list O -> list O -> W -> W -> Prop;
  release : O -> option E -> W -> W -> Prop;
  free : nat -> W -> W -> Prop
}.
Arguments create {W O E} _.
Arguments reserve {W O E} _.
Arguments populate {W O E} _.
Arguments release {W O E} _.
Arguments free {W O E} _.

Definition project {W A O E} (m : evaluator W A O E) : profile W O E :=
  {| create := make_names m; reserve := reserve_vector m;
     populate := Evaluation.populate m; release := FrameScopes.release (frames m);
     free := free_vector m |}.

Definition storage (O : Type) := (O * option nat)%type.

Section Temporary.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable args : vector_args O.
  Local Notation count := (length (vector_values args)).

  (* The tuple receives the keyword names. The vector holds borrowed
     positional arguments followed by borrowed keyword values. *)
  Definition place (names : O) : effect W (option nat) E :=
    λ w out t,match out with
    | Returned (Some n) => n = count ∧ ∃ u,
        reserve p n w true u ∧ populate p names (vector_keys args) (vector_values args) u t
    | Returned None => reserve p count w false t
    | Raised _ => False
    end.

  Definition acquire : effect W (storage O) E :=
    extend pair (release p) (create p (length (vector_keys args))) place.

  Definition free_live n (_ : option E) := free p n.
  Definition close := combine (release p) (optional free_live).

  Variable use : O -> effect W O E.

  Definition body (token : storage O) :=
    match token.2 with
    | Some _ => present (use token.1)
    | None => succeed None
    end.

  Definition evaluate := scoped acquire body close.

  Lemma placed names w out t :
    chain (on_error (release p) names (place names))
      (λ cap,cleanup close (names,cap) (body (names,cap))) w out t ↔
    ∃ ok u,reserve p count w ok u ∧
      if ok then ∃ ready done,
        populate p names (vector_keys args) (vector_values args) u ready ∧
        cleanup (release p) names (present (use names)) ready out done ∧ free p count done t
      else cleanup (release p) names (succeed None) u out t.
  Proof.
    split.
    - intros ([[n|]|e] & ready & Hplace & Hbody).
      + destruct Hplace as [-> [u [Hr Hp]]].
        rewrite /close cleanup_both in Hbody.
        destruct Hbody as (done & Hrun & Hfree).
        exists true,u. split; first done. by exists ready,done.
      + rewrite /close cleanup_both in Hbody.
        destruct Hbody as (done & Hrun & ->). by exists false,ready.
      + by destruct Hplace as (u & [] & _).
    - intros ([|] & u & Hr & Hbody).
      + destruct Hbody as (ready & done & Hp & Hrun & Hfree).
        exists (Returned (Some count)),ready. split.
        * split; first done. by exists u.
        * rewrite /close cleanup_both. by exists done.
      + exists (Returned None),u. split; first done.
        rewrite /close cleanup_both. by exists t.
  Qed.

  (* No allocation failure can manufacture a Python exception here.
     A failure in tuple construction or in the callee does propagate. *)
  Lemma silent_failure w t :
    evaluate w (Returned None) t ↔ ∃ names s u,
      create p (length (vector_keys args)) w (Returned names) s ∧
      reserve p count s false u ∧ release p names None u t.
  Proof.
    rewrite /evaluate /scoped /acquire continue_extend chain_returned. split.
    - intros (names & s & Hname & Hrun). apply placed in Hrun.
      destruct Hrun as ([|] & u & Hr & Hrun).
      + destruct Hrun as (ready & done & _ & (finish & Hnull & _) & _).
        exact (False_rect _ (present_nonnull _ _ _ Hnull)).
      + destruct Hrun as (finish & [_ ->] & Hd). by exists names,s,u.
    - intros (names & s & u & Hname & Hr & Hd).
      exists names,s. split; first done. apply placed.
      exists false,u. split; first done. by exists u.
  Qed.
End Temporary.

Theorem agrees {W A O E} (m : evaluator W A O E) args use w out t :
  evaluate (project m) args use w out t ↔
  chain (make_names m (length (vector_keys args)))
    (λ names,with_vector m args names (use names)) w out t.
Proof.
  rewrite /evaluate /scoped /acquire continue_extend.
  apply chain_iff; first done. intros names s r u.
  exact (placed (project m) args use names s r u).
Qed.
