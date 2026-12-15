From Stdlib Require Import ZArith Lia.
From SnakeEyes.Runtime Require Import Result Length Indexed.
Local Open Scope Z_scope.

Section Index.
  Context {W O E : Type} {m : Z}.
  Variable model : sequence_model W O E m.
  Variable x : O.
  Variable w : W.
  Variable n : Z.

  Definition known_adjustment (index : api_result Z E) mid :=
    forall out after, adjust (seq_length model) (has_seq_length model) x w n out after ->
      out = index /\ after = mid.

  Lemma direct :
    0 <= n \/ has_seq_length model w x = false -> known_adjustment (Returned n) w.
  Proof.
    intros H out after Hstep. inversion Hstep; subst; auto; destruct H; (lia || congruence).
  Qed.

  Definition adjusted (length : api_result (length_value m) E) :=
    match length with Returned k => Returned (n + length_Z k) | Raised e => Raised e end.

  (* Python adds the length exactly once. The adjusted index can remain
     negative, and the item callback sees the world after the length call. *)
  Lemma known_length result mid :
    n < 0 -> has_seq_length model w x = true ->
    (forall out after, seq_length model x w out after -> out = result /\ after = mid) ->
    known_adjustment (adjusted result) mid.
  Proof.
    intros Hn Hslot Hlength out after Hstep.
    inversion Hstep as [[Hpos|Habsent]|k last _ _ Hk|e last _ _ He]; subst.
    - lia.
    - congruence.
    - destruct (Hlength _ _ Hk) as [<- ->]. auto.
    - destruct (Hlength _ _ He) as [<- ->]. auto.
  Qed.

  Context {R : Type}.
  Variable invoke : O -> Z -> W -> api_result R E -> W -> Prop.

  Definition dispatch (index : api_result Z E) mid :=
    match index with
    | Returned i => invoke x i mid
    | Raised e => fun out after => out = Raised e /\ after = mid
    end.

  Lemma known_index op index mid out after :
    has_action model op w x = true -> known_adjustment index mid ->
    sequence_call (seq_length model) (has_seq_length model)
      (has_action model) (missing_action model) invoke op x w n out after ->
    dispatch index mid out after.
  Proof.
    intros Hslot Hadjust Hstep. inversion Hstep as
      [e last Hbad|e last _ Herr|i next result last _ Hi Hcall]; subst.
    - congruence.
    - destruct (Hadjust _ _ Herr) as [<- <-]. split; reflexivity.
    - destruct (Hadjust _ _ Hi) as [<- <-]. exact Hcall.
  Qed.
End Index.
