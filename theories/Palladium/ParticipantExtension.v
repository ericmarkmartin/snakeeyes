From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct ExpressionFrame
  FrameControl FrameExtension ParticipantSum.

(* Ordinary steps project exactly and leave the binding's auxiliary
   state alone. A request may change that state while suspended.
   This law says nothing about how a different native method runs. *)
Record participant_extension {W V Id E L C K : Type}
    (view : V -> W) (steady : V -> V -> Prop)
    (source : participant W Id E L C K) (target : participant V Id E L C K) := {
  extended_launch : ∀ k f xs, launch target k f xs = launch source k f xs;
  extended_restore : ∀ k r, restore target k r = restore source k r;
  extended_move : ∀ c v e op t, move target c (v,e) op t <->
    move source c (view v,e) op (view t) ∧ steady v t
}.
Arguments extended_launch {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments extended_restore {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments extended_move {_ _ _ _ _ _ _ _ _ _ _} _.

Section Composition.
  Context {W V U Id E L C K : Type}.
  Variable view : V -> W.
  Variable steady : V -> V -> Prop.
  Variable source : participant W Id E L C K.
  Variable middle : participant V Id E L C K.
  Variable extension : participant_extension view steady source middle.

  Lemma extension_layers (forget : U -> V) (fixed : U -> U -> Prop)
      (target : participant U Id E L C K) :
    participant_extension forget fixed middle target ->
    participant_extension (λ t, view (forget t))
      (λ s t, steady (forget s) (forget t) ∧ fixed s t) source target.
  Proof.
    intros H. constructor.
    - intros. by rewrite (extended_launch H) (extended_launch extension).
    - intros. by rewrite (extended_restore H) (extended_restore extension).
    - intros. rewrite (extended_move H) (extended_move extension). naive_solver.
  Qed.

  Context {L' C' K' : Type}.
  Variable other : participant W Id E L' C' K'.
  Variable lifted : participant V Id E L' C' K'.

  Lemma extension_members :
    participant_extension view steady other lifted ->
    participant_extension view steady (participant_sum source other) (participant_sum middle lifted).
  Proof.
    intros H. constructor.
    - intros [k|k] f xs; cbn [launch participant_sum start_member].
      + by rewrite (extended_launch extension).
      + by rewrite (extended_launch H).
    - intros [k|k] r; cbn [restore participant_sum restore_member].
      + by rewrite (extended_restore extension).
      + by rewrite (extended_restore H).
    - intros [c|c] v e op t; cbn [move participant_sum member_move].
      + setoid_rewrite (extended_move extension). naive_solver.
      + setoid_rewrite (extended_move H). naive_solver.
  Qed.
End Composition.

Definition same_private {W S} (v t : W * S) := t.2 = v.2.

Lemma extension_frame `{EqDecision Name} {W Id L : Type} (S : Type)
    (api : expression_runtime W Id) (bodies : L -> expression_body Name Id) :
  participant_extension fst same_private (frame_participant api bodies)
    (frame_participant (extend_expression S api) bodies).
Proof.
  constructor; try done.
  intros c [w s] e op [u t]. by apply frame_step_product.
Qed.
