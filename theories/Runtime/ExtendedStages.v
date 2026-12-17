From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Evaluation
  ExtendLaw ScopedCall ScopedOutcome ScopedAgreement EvalInvocation ExtendedVector.

(* A successful defaults conversion always supplies a tuple, even when
   there are no positional defaults. The builtins dictionary is borrowed.
   Only the keyword path creates a second tuple and value vector. *)
Record profile (W A O E : Type) := {
  make_tuple : list O -> effect W O E;
  locate : O -> effect W O E;
  vectors : ExtendedVector.profile W O E;
  functions : EvalInvocation.profile W A O E
}.
Arguments make_tuple {W A O E} _.
Arguments locate {W A O E} _.
Arguments vectors {W A O E} _.
Arguments functions {W A O E} _.

Definition request (O : Type) := (environment O * parameters O)%type.
Definition resolved (O : Type) := (request O * O * O)%type.
Definition packet (O : Type) := (resolved O * option (O * nat))%type.

Section Arguments.
  Context {O : Type}.

  Definition vector_for (a : resolved O) := arguments a.1.1.2.
  Definition invoke_with (a : resolved O) names :=
    let env := a.1.1.1 in let params := a.1.1.2 in
    Request (Constructor (compiled env) (global_dict env) a.2 (Some a.1.2)
      (keyword_defaults params) (closure params)) (locals env) (vector_for a) names.
  Definition packed (x : packet O) := invoke_with x.1 (fst <$> x.2).
End Arguments.

Section Evaluate.
  Context {W A O E : Type}.
  Variable p : profile W A O E.
  Local Notation v := (vectors p).
  Local Notation drop := (release v).

  Definition make (x : request O) := make_tuple p (defaults x.2).
  Definition find (x : request O * O) := locate p (global_dict x.1.1).
  Definition call (a : resolved O) names :=
    EvalInvocation.call (functions p) drop (invoke_with a names).
  Definition with_names a names := call a (Some names).
  Definition branch (a : resolved O) :=
    match vector_keywords (vector_for a) with
    | [] => present (call a None)
    | _ :: _ => ExtendedVector.evaluate v (vector_for a) (with_names a)
    end.
  Definition use (x : request O) defs :=
    chain (find (x,defs)) (λ b,branch (x,defs,b)).
  Definition evaluate x := scoped (make x) (use x) drop.

  Lemma silent_branch a w t :
    branch a w (Returned None) t ↔
    vector_keywords (vector_for a) ≠ [] ∧ ∃ names before failed,
      create v (length (vector_keys (vector_for a))) w (Returned names) before ∧
      reserve v (length (vector_values (vector_for a))) before false failed ∧
      drop names None failed t.
  Proof.
    rewrite /branch. destruct (vector_keywords (vector_for a)) as [|arg kws].
    - split; [intros Hnull; exfalso; exact (present_nonnull _ _ _ Hnull)|].
      by intros [Hnil _]; exfalso;apply Hnil.
    - rewrite ExtendedVector.silent_failure. split; [by split|by intros [_ Hfail]].
  Qed.

  (* This characterizes every stage of the allocation-failure path,
     including callbacks triggered by releasing each temporary. *)
  Theorem silent_failure x w t :
    evaluate x w (Returned None) t ↔
    vector_keywords (arguments x.2) ≠ [] ∧ ∃ defs made b found names before failed done,
      make x w (Returned defs) made ∧ find (x,defs) made (Returned b) found ∧
      create v (length (vector_keys (arguments x.2))) found (Returned names) before ∧
      reserve v (length (vector_values (arguments x.2))) before false failed ∧
      drop names None failed done ∧ drop defs None done t.
  Proof.
    rewrite /evaluate ScopedOutcome.success. split.
    - intros (defs & made & done & Hdef & Huse & Hd).
      rewrite /use chain_returned in Huse.
      destruct Huse as (b & found & Hb & Hbranch).
      apply silent_branch in Hbranch as [Hkw (names & before & failed & Hn & Hr & Hclose)].
      split; first done. by exists defs,made,b,found,names,before,failed,done.
    - intros [Hkw (defs & made & b & found & names & before & failed & done &
          Hdef & Hb & Hn & Hr & Hclose & Hd)].
      exists defs,made,done. split; first done. split; last done.
      rewrite /use chain_returned. exists b,found. split; first done.
      apply silent_branch. split; first done. by exists names,before,failed.
  Qed.
End Evaluate.

Section Projection.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.

  Definition project : profile W A O E := {|
    make_tuple := make_defaults m; locate := resolve m;
    vectors := ExtendedVector.project m; functions := EvalInvocation.project m
  |}.

  Lemma branch_agrees env params defs b w out t :
    branch project (env,params,defs,b) w out t ↔
    extended_body m env params defs b w out t.
  Proof.
    rewrite /branch /extended_body /vector_for /=.
    destruct (vector_keywords (arguments params)); first done.
    exact (ExtendedVector.agrees m (arguments params)
      (with_names project (env,params,defs,b)) w out t).
  Qed.

  Theorem agrees env params w out t :
    evaluate project (env,params) w out t ↔ eval_extended m env params w out t.
  Proof.
    apply chain_iff; first done. intros defs s r u. apply cleanup_iff; last done.
    intros v r' t'. apply chain_iff; first done. intros b y z k. apply branch_agrees.
  Qed.
End Projection.
