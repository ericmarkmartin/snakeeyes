From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop
  CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP
  ParticipantSum TailService TailGraph DescriptorPlan.

Lemma selected_getter {Id Slot} (slots : Id -> descriptor_slots Slot) cls instance d g :
  select_read slots cls instance = CallGetter d g ->
  cls = Some d ∧ getter (slots d) = Some g.
Proof.
  destruct cls as [x|]; last by destruct instance.
  unfold select_read. destruct (getter (slots x)) as [f|] eqn:Hg;
    destruct (setter (slots x)),instance; try done; by intros [= <- <-].
Qed.

Section Graph.
  Context {W : Type} `{Countable Id}.
  Variable model : attribute_model W Id Id Id.
  Variable invalid missing : Id.
  Local Notation heap := (graph model).
  Local Notation plan := (descriptor_plan model invalid missing).

  Definition getters_live :=
    ∀ w d f, heap_closed (heap w) -> live (heap w) d ->
      getter (descriptor model w d) = Some f -> live (heap w) f.

  Lemma class_getters_live key :
    (∀ w d f, live (heap w) d -> getter (descriptor model w d) = Some f ->
      class_field (heap w) (ancestors model w) d key = Some f) ->
    getters_live.
  Proof.
    intros Hclass w d f Hclosed Hd Hg.
    exact (class_field_live _ _ _ _ _ Hclosed (Hclass w d f Hd Hg)).
  Qed.

  Hypothesis Hget : getters_live.
  Hypothesis Herr : ∀ w, live (heap w) invalid ∧ live (heap w) missing.

  Theorem descriptor_live : tail_live heap plan tt.
  Proof.
    intros w raw Hclosed Hlive. destruct (Herr w) as [Hbad Hmiss].
    unfold descriptor_plan. destruct raw as [|x [|name [|z xs]]]; try done.
    destruct (plain_name model w x name) as [key|]; last done.
    have Htarget y : read_target (read_route_at model w x key) = Some y -> live (heap w) y
      by apply read_target_live.
    destruct (read_route_at model w x key) as [y|d g|] eqn:Hroute; last done.
    - by apply Htarget.
    - have Hd : live (heap w) d by apply Htarget.
      apply selected_getter in Hroute as [_ Hg].
      apply Forall_cons in Hlive as [Hx _]. destruct Hx as [c Hx].
      unfold getter_request. rewrite Hx.
      constructor; first exact (Hget w d g Hclosed Hd Hg).
      constructor; first done. constructor; first by exists c.
      constructor; [by apply live_class; eapply class_of_live|done].
  Qed.

  Lemma descriptor_error w raw e : plan w tt raw = AnswerNow (Raised e) ->
    e = invalid ∨ e = missing.
  Proof.
    unfold descriptor_plan. destruct raw as [|x [|name [|z xs]]]; try by intros [= ->]; auto.
    destruct (plain_name model w x name) as [key|]; last by intros [= ->]; auto.
    destruct (read_route_at model w x key) as [y|d g|]; [done| |by intros [= ->]; auto].
    unfold getter_request. destruct (heap w !! x) as [[c|]|]; try done; by intros [= ->]; auto.
  Qed.

  Context {Frame Native C K : Type}
    `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable member : participant_embedding (tail_service plan) (program_part p).
  Variable γ : object_names.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation shared := (physical δ (graph_runtime heap γ id extra)).
  Local Notation entry := (member_label member tt).

  Theorem descriptor_body :
    (∀ w e, e = invalid ∨ e = missing -> extra w None ==∗ extra w (Some e)) ->
    call_spec m shared (root γ) (stack_call p δ) -∗
    body_spec m shared (root γ) entry (stack_body p δ entry).
  Proof.
    intros Hraise. exact (graph_tail_body plan tt γ heap extra descriptor_live
      (λ w raw e He, Hraise w e (descriptor_error w raw e He)) p member δ).
  Qed.
End Graph.
