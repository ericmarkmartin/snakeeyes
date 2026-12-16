From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution LocalProjection.
From SnakeEyes.Palladium Require Import ParticipantExtension.

Definition external_label {Frame Native} (tag : option Native) : destination Frame Native :=
  match tag with Some key => NativeEntry key | None => OtherEntry end.

Section Projection.
  Context {W V Id E Frame Native A B C K D L : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable stable steady : V -> V -> Prop.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable original : participant W Id E Frame A B.
  Variable extended : participant V Id E Frame A B.
  Variable source : participant W Id E (option Native) C K.
  Variable target : participant V Id E (option Native) D L.
  Local Notation select' := (λ f xs v, choose f xs (view v)).
  Local Notation high := (stack_semantics (mixed choose original source)).
  Local Notation low := (stack_semantics (mixed select' extended target)).
  Local Notation subcalls := (projected view valid stable (call high)).

  Hypothesis Hvalid : ∀ v t, valid v -> stable v t -> valid t.
  Hypothesis Htrans : ∀ v u t, stable v u -> stable u t -> stable v t.
  Hypothesis Hsteady : ∀ v t, steady v t -> stable v t.
  Hypothesis Hextension : participant_extension view steady original extended.

  (* A native implementation can use a different control language
     and suspension protocol. Its local proof receives projected
     executions of all its own completed subcalls. *)
  Definition projects_external := ∀ tag f xs v r t,
    choose f xs (view v) = external_label tag ->
    local_entry target subcalls tag f xs v r t -> valid v ->
    local_entry source (call high) tag f xs (view v) r (view t) ∧ stable v t.

  Lemma project_host key f xs v r t :
    local_entry extended subcalls key f xs v r t -> valid v ->
    local_entry original (call high) key f xs (view v) r (view t) ∧ stable v t.
  Proof.
    have Hmove : ∀ c v e op t, valid v -> move extended c (v,e) op t ->
        move original c (view v,e) op (view t) ∧ stable v t.
    { intros c s e op u _ [Hstep Hfixed]%(extended_move Hextension).
      split; first done. by apply Hsteady. }
    rewrite /local_entry -(extended_launch Hextension).
    exact (project_local view valid stable (call high) Hvalid Htrans extended original
      (extended_restore Hextension) Hmove _ (v,None) r t).
  Qed.

  Theorem project_participants :
    projects_external ->
    ∀ f xs v r t, call low f xs v r t -> valid v ->
      call high f xs (view v) r (view t) ∧ stable v t.
  Proof.
    intros Hnative. apply (call_induction select' extended target subcalls).
    intros g ys s out u Hrun Hv.
    rewrite completed_fixpoint. unfold local_dispatch in Hrun |- *.
    destruct (choose g ys (view s)) as [key|key|] eqn:Hsel.
    - exact (project_host key g ys s out u Hrun Hv).
    - exact (Hnative (Some key) g ys s out u Hsel Hrun Hv).
    - exact (Hnative None g ys s out u Hsel Hrun Hv).
  Qed.
End Projection.
