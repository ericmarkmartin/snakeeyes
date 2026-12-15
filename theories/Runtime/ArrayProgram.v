From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Runtime Require Import EffectLoop.
From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import ArrayDrain.
Import ListNotations.
From SnakeEyes.Runtime Require Import EffectProgram ArrayTrace.

Record array_program (W O M N C A E : Type) := ArrayProgram {
  allocate : N -> program W C E;
  advance : O -> M -> program W (option O) E;
  transfer : C -> O -> program W C E;
  complete : C -> program W A E;
  abort : C -> E -> W -> W
}.
Arguments ArrayProgram {W O M N C A E} _ _ _ _ _.
Arguments allocate {W O M N C A E} _.
Arguments advance {W O M N C A E} _.
Arguments transfer {W O M N C A E} _.
Arguments complete {W O M N C A E} _.
Arguments abort {W O M N C A E} _.

Section Execute.
  Context {W O M N C A E : Type}.
  Variable p : array_program W O M N C A E.

  Definition model : array_worker W O M N C A E :=
    ArrayWorker (λ n, related (allocate p n))
      (λ it token, related (advance p it token))
      (λ c x, related (transfer p c x))
      (λ c, related (complete p c))
      (λ c e w last, last = abort p c e w).

  Variable it : O.
  Variable token : M.
  Local Notation answer := (api_result A E * W)%type.
  Local Notation next := (advance p it token).

  (* An exhausted simulation budget gives no conclusion about the
     runtime. In particular it cannot turn a long iteration into an error. *)
  Fixpoint simulate fuel c w : option answer :=
    match fuel with
    | 0%nat => None
    | S fuel =>
        match next w with
        | (Raised e,mid) => Some (Raised e,abort p c e mid)
        | (Returned None,mid) => Some (complete p c mid)
        | (Returned (Some x),mid) =>
            match transfer p c x mid with
            | (Raised e,after) => Some (Raised e,after)
            | (Returned d,after) => simulate fuel d after
            end
        end
    end.

  Definition execute fuel n w :=
    match allocate p n w with
    | (Raised e,mid) => Some (@Raised A _ e,mid)
    | (Returned c,mid) => simulate fuel c mid
    end.

  Lemma simulate_ok fuel c w out last :
    simulate fuel c w = Some (out,last) ->
    effect_at (drain model it token c) w out last.
  Proof.
    revert c w. induction fuel as [|fuel IH]; intros c w; first discriminate.
    have Hread : effect_at (read model it token) w (next w).1 (next w).2 by intros.
    simpl. destruct (next w) as [[ [x|] |e] mid] eqn:Hstep; simpl in Hread.
    - have Hstore : effect_at (store model c x) mid
        (transfer p c x mid).1 (transfer p c x mid).2 by intros.
      destruct (transfer p c x mid) as [[d|e] after] eqn:Htransfer; simpl in Hstore.
      + intros H. exact (yielded model it token c w x mid d after out last Hread Hstore
          (IH d after H)).
      + intros [= <- <-]. exact (write_error model it token c w x mid e after Hread Hstore).
    - have Hfinish : effect_at (finish model c) mid
        (complete p c mid).1 (complete p c mid).2 by intros.
      destruct (complete p c mid) as [result after]. intros [= <- <-].
      exact (exhausted model it token c w mid result after Hread Hfinish).
    - intros [= <- <-]. exact (read_error model it token c w e mid (abort p c e mid) Hread ltac:(by intros)).
  Qed.

  Lemma execute_ok fuel n w out last :
    execute fuel n w = Some (out,last) ->
    effect_at (build model it token n) w out last.
  Proof.
    have Hseed : effect_at (seed model n) w (allocate p n w).1 (allocate p n w).2 by intros.
    rewrite /execute. destruct (allocate p n w) as [[c|e] mid]; simpl in Hseed.
    - intros H. exact (chain_success_at _ _ _ _ _ _ _ Hseed (simulate_ok fuel c mid _ _ H)).
    - intros [= <- <-]. by apply chain_error_at.
  Qed.

  Lemma pair_of {B} (f : program W B E) w out after :
    related f w out after -> f w = (out,after).
  Proof. intros [-> ->]. by destruct (f w). Qed.

  Lemma read_result w out mid :
    read model it token w out mid -> next w = (out,mid).
  Proof. apply pair_of. Qed.

  Lemma stored_result c x w out mid :
    store model c x w out mid -> transfer p c x w = (out,mid).
  Proof. apply pair_of. Qed.

  Lemma finished_result c w out mid :
    finish model c w out mid -> complete p c w = (out,mid).
  Proof. apply pair_of. Qed.

  Lemma simulate_complete c w out last :
    drain model it token c w out last ->
    exists fuel, simulate fuel c w = Some (out,last).
  Proof.
    intros Hrun. induction Hrun as [c w d mid out after Hstep Htail IH|
      c w answer after Hstep|c w e after Hstep].
    - destruct IH as [fuel IH]. apply accepted in Hstep as (x & first & Hread & Hwrite).
      exists (S fuel). by rewrite /= (read_result _ _ _ Hread)
        (stored_result _ _ _ _ _ Hwrite).
    - inversion Hstep; subst. exists 1%nat.
      match goal with
      | Hread : read _ _ _ _ _ _, Hfinish : finish _ _ _ _ _ |- _ =>
          by rewrite /= (read_result _ _ _ Hread) (finished_result _ _ _ _ Hfinish)
      end.
    - apply terminal_step in Hstep.
      destruct Hstep as [(mid & Hr & Habort)|
        [(x & mid & Hr & He)|(mid & Hr & He)]];
        exists 1%nat; rewrite /= (read_result _ _ _ Hr).
      + by rewrite Habort.
      + by rewrite (stored_result _ _ _ _ _ He).
      + by rewrite (finished_result _ _ _ _ He).
  Qed.

  Lemma execute_complete n w out last :
    build model it token n w out last -> exists fuel, execute fuel n w = Some (out,last).
  Proof.
    intros ([c|e] & mid & Hseed & Hrun).
    - destruct (simulate_complete c mid out last Hrun) as [fuel Hsim].
      exists fuel. by rewrite /execute (pair_of (allocate p n) _ _ _ Hseed).
    - destruct Hrun as [-> ->]. exists 0%nat.
      by rewrite /execute (pair_of (allocate p n) _ _ _ Hseed).
  Qed.

  Lemma trace_exact n w out last :
    build model it token n w out last <->
      exists fuel, execute fuel n w = Some (out,last).
  Proof.
    split; first apply execute_complete.
    intros (fuel & Hrun). by apply (execute_ok _ _ _ _ _ Hrun).
  Qed.
End Execute.
