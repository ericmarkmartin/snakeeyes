From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution SequentialEmbedding.

Definition completes_in {T V State} (m : sequential T V State) n p σ v τ :=
  nsteps (Λ:=sequential_language m) n ([p],σ) [] ([result_term m v],τ).

Section Steps.
  Context {T V State : Type}.
  Variable m : sequential T V State.

  Lemma completes_more n p σ v τ :
    completes_in m (S n) p σ v τ <->
    ∃ q υ, advance m p σ q υ ∧ completes_in m n q υ v τ.
  Proof. apply sequential_more. Qed.

  Lemma completes_value n v σ r τ :
    completes_in m n (result_term m v) σ r τ <-> n = 0 ∧ v = r ∧ σ = τ.
  Proof.
    have Hvalue : ∀ x, result_of m (result_term m x) = Some x :=
      to_of_val (Λ:=sequential_language m).
    split.
    - destruct n as [|n].
      + unfold completes_in. inversion 1; subst.
        have Hv : Some v = Some r by rewrite -(Hvalue v) -(Hvalue r); congruence.
        by injection Hv as ->.
      + intros (q & υ & Hstep & _)%completes_more.
        have H : result_of m (result_term m v) = None.
        { eapply (val_stuck (Λ:=sequential_language m) _ _ [] _ _ []). done. }
        by rewrite Hvalue in H.
    - intros [-> [-> ->]]. constructor.
  Qed.
End Steps.

Section Composition.
  Context {T U A B State : Type}.
  Variable inner : sequential T A State.
  Variable outer : sequential U B State.
  Variable embed : T -> U.
  Hypothesis Hctx : sequential_context inner outer embed.

  (* Split a complete trace at the subprogram's first return, keeping
     intermediate state and exact costs. The outer continuation may
     perform an arbitrary number of further steps. *)
  Theorem completes_bind n p σ r τ :
    completes_in outer n (embed p) σ r τ <->
    ∃ v υ k l, n = k + l ∧ completes_in inner k p σ v υ ∧
      completes_in outer l (embed (result_term inner v)) υ r τ.
  Proof.
    destruct Hctx as [Hactive Hforward Hback]. split.
    - induction n as [|n IH] in p, σ |- *; intros Hrun;
        destruct (result_of inner p) as [v|] eqn:Hv.
      + apply (of_to_val (Λ:=sequential_language inner) p v) in Hv as <-.
        exists v, σ, 0, 0. split; [done|split; [constructor|done]].
      + have Hval : result_of outer (result_term outer r) = Some r :=
          to_of_val (Λ:=sequential_language outer) r.
        have Hneq := Hactive p Hv. inversion Hrun; subst. congruence.
      + apply (of_to_val (Λ:=sequential_language inner) p v) in Hv as <-.
        exists v, σ, 0, (S n). split; [done|split; [constructor|done]].
      + apply completes_more in Hrun as (d & υ & Hmove & Hrun).
        destruct (Hback _ _ _ _ Hv Hmove) as (q & -> & Hstep).
        destruct (IH _ _ Hrun) as (v & s & k & l & -> & Hp & Hrest).
        exists v,s,(S k),l. split; first done. split; last done.
        apply completes_more. by exists q,υ.
    - intros (v & υ & k & l & -> & Hrun & Hrest).
      induction k as [|k IH] in p, σ, Hrun |- *.
      + inversion Hrun; subst. done.
      + apply completes_more in Hrun as (q & s & Hstep & Hrun).
        apply completes_more. exists (embed q),s. split; [by apply Hforward|by apply IH].
  Qed.
End Composition.
