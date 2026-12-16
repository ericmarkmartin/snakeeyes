From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords ParseUnits
  SparsePinned KeywordCode KeywordScan KeywordSteps.

(* One positional input, an omitted optional unit, and a keyword-only
   test. The saved count decides whether there will be a final probe
   for the positional name. The actual answer uses the current state. *)
Definition program {O} (x : O) count := compile limits sparse_names [x] count.
Definition check {O} : code O := Lookup [120%Z] false
  (Error (Leftovers sparse_names)) (Error (Problem DuplicateArgument)).

Section Paths.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable c : control W O E.

  (* The extra entry at the start need not survive. Even if the current
     dictionary is empty, leftover validation can diagnose an error. *)
  Inductive ending (w : W) : nat -> api_result unit E -> W -> Prop :=
    | Exhausted : ending w 1 (Returned tt) w
    | ProbeError e after :
        returns (get c [120%Z] w) (Raised e) after ->
        ending w 2 (Raised e) after
    | NoDuplicate mid e after :
        returns (get c [120%Z] w) (Returned None) mid ->
        returns (diagnose c (Leftovers sparse_names) mid) e after ->
        ending w 2 (Raised e) after
    | Duplicate x mid released e after :
        returns (get c [120%Z] w) (Returned (Some x)) mid ->
        fixed (release c x None mid) released ->
        returns (diagnose c (Problem DuplicateArgument) released) e after ->
        ending w 2 (Raised e) after.

  Lemma finish_check w count out after :
    ending w count out after ->
    (count = 1 /\ out = Returned tt /\ after = w) \/
    (count = 2 /\ produces (scan m c check [] w) [] out after).
  Proof.
    intros H. destruct H as [|e last Hg|mid e last Hg Hd|x mid dropped e last Hg Hr Hd];
      first by left. all: right; split; first done.
    - eapply lookup_exact; first exact Hg. done.
    - eapply lookup_exact; first exact Hg.
      exact (error_exact m c _ [] _ _ _ Hd).
    - eapply lookup_exact; first exact Hg.
      eapply discard_exact; first exact Hr.
      exact (error_exact m c _ [] _ _ _ Hd).
  Qed.

  (* The first unit registers one cleanup. Its argument is released
     before probing the skipped unit, then the test obtains a temporary. *)
  Definition opened a x z w y ready :=
    exists acquired dropped skipped,
      returns (advance m a x w) (Returned (y,true)) acquired /\
      fixed (release c x None acquired) dropped /\
      returns (get c [121%Z] dropped) (Returned None) skipped /\
      returns (get c [122%Z] skipped) (Returned (Some z)) ready.

  Lemma first_three a g p x z w y ready count steps out after :
    opened a x z w y ready ->
    (count = 1 \/ count = 2) ->
    produces (temporary m c true z
      (scan m c (if Nat.eqb count 1 then Done else check)) [p] ready)
      steps out after ->
    produces (scan m c (program x count) [a;g;p] w)
      (Wrote y true :: Skipped :: steps) out after.
  Proof.
    intros (acquired & dropped & skipped & Ha & Hr & Hy & Hz) Hcount H.
    destruct Hcount as [-> | ->].
    all: eapply convert_exact; [exact Ha|exact Hr|].
    all: eapply lookup_exact; first exact Hy.
    all: apply skip_exact; eapply lookup_exact; [exact Hz|exact H].
  Qed.

  Definition converted y flag (out : api_result unit E) : answer Y E :=
    finished [Wrote y true; Skipped; Wrote flag false] out.

  Definition cleanup a y (out : api_result unit E) w after :=
    match out with
    | Returned _ => after = w
    | Raised e => dispose m a y e w after
    end.

  Lemma single_cleanup a g p y last out w after :
    (match last with Wrote _ true => False | _ => True end) ->
    fixed (cleanup a y out w) after ->
    fixed (complete m [a;g;p] [Wrote y true;Skipped;last] out w) after.
  Proof.
    intros Hlast H z. destruct out as [[]|e]; first exact (H z).
    destruct last as [|v|v []]; try done.
    all: split; [intros (mid & Hd & ->); by apply H|intros ->; exists after; split; [by apply H|done]].
  Qed.

  Theorem converted_exact a g p x z w y ready flag tested dropped count out mid after :
    opened a x z w y ready ->
    returns (advance m p z ready) (Returned (flag,false)) tested ->
    fixed (release c z None tested) dropped ->
    ending dropped count out mid ->
    fixed (cleanup a y out mid) after ->
    returns (parse m c (program x count) [a;g;p] w) (converted y flag out) after.
  Proof.
    intros Hopen Hv Hr Hend Hcleanup.
    refine (parse_exact m c _ _ _ [Wrote y true;Skipped;Wrote flag false] out mid _ _ _);
      last by apply single_cleanup.
    destruct (finish_check _ _ _ _ Hend) as [(-> & -> & ->)|[-> H]].
    - eapply first_three; [exact Hopen|by left|].
      eapply convert_exact; [exact Hv|exact Hr|exact (done_exact m c [] dropped)].
    - eapply first_three; [exact Hopen|by right|].
      eapply convert_exact; [exact Hv|exact Hr|exact H].
  Qed.

  (* If the converter itself failed, release the argument with the
     exception pending, skip the entire duplicate pass and roll back. *)
  Theorem refused_test a g p x z w y ready written e failed dropped count after :
    opened a x z w y ready -> count = 1 \/ count = 2 ->
    returns (advance m p z ready) (Raised (written,e)) failed ->
    fixed (release c z (Some e) failed) dropped ->
    fixed (dispose m a y e dropped) after ->
    returns (parse m c (program x count) [a;g;p] w)
      (Answer [Disposed y;Unchanged;initial (FailedAt written)] (Raised e)) after.
  Proof.
    intros Hopen Hcount Hv Hr Hd.
    refine (parse_exact m c _ _ _ [Wrote y true;Skipped;FailedAt written] (Raised e)
      dropped _ _ _).
    - eapply first_three; [exact Hopen|exact Hcount|].
      exact (refused_exact m c p z _ [] ready written e failed dropped Hv Hr).
    - by apply single_cleanup.
  Qed.
End Paths.
