From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.

(* A runtime can have work to do between a raising operation and
   publication of its exception. The producer has already changed
   the world. The caller cannot resume until delivery finishes. *)
Record delivery (W E Task : Type) := Delivery {
  begin_delivery : E -> Task;
  deliver : Task -> W -> option Task -> W -> Prop
}.
Arguments Delivery {W E Task} _ _.
Arguments begin_delivery {W E Task} _.
Arguments deliver {W E Task} _.

Section Delivery.
  Context {W E Task : Type}.
  Variable d : delivery W E Task.

  Inductive delivery_path : Task -> W -> W -> Prop :=
  | DeliveryDone t w u :
      deliver d t w None u -> delivery_path t w u
  | DeliveryMore t w s u v :
      deliver d t w (Some s) u -> delivery_path s u v -> delivery_path t w v.

  (* An invariant for all intermediate steps gives progress and
     partial correctness. A finite path is a separate obligation. *)
  Definition delivery_safe t w (post : W -> Prop) :=
    ∃ inv : Task -> W -> Prop, inv t w ∧
      ∀ s u, inv s u ->
        (∃ next v, deliver d s u next v) ∧
        ∀ next v, deliver d s u next v ->
          match next with Some q => inv q v | None => post v end.

  Lemma delivery_result t w u post :
    delivery_safe t w post -> delivery_path t w u -> post u.
  Proof.
    intros (inv & H & Hi) Hpath. induction Hpath.
    - exact (proj2 (Hi _ _ H) _ _ H0).
    - apply IHHpath. exact (proj2 (Hi _ _ H) _ _ H0).
  Qed.

  Context {Id Label C K : Type}.
  Variable producer : participant W Id E Label C K.
  Local Notation code := (C + C * E * Task)%type.
  Local Notation original := (command Id E C K).
  Local Notation wrapped := (command Id E code K).

  (* Only a fresh exception starts delivery. Resuming a suspended
     frame with an exception, or propagating that exception to the
     next frame, does not publish it a second time. *)
  Definition prepare_delivery (before : option E) (act : original) : wrapped :=
    match act with
    | Continue c err =>
        match before, err with
        | None, Some e => Continue (inr (c,e,begin_delivery d e)) None
        | _, _ => Continue (inl c) err
        end
    | Request f xs k => Request f xs k
    | Respond r => Respond r
    end.

  Definition finish_delivery (c : C) (e : E) (next : option Task) : wrapped :=
    match next with
    | Some t => Continue (inr (c,e,t)) None
    | None => Continue (inl c) (Some e)
    end.

  Definition delivery_move (a : code) (σ : W * option E) (act : wrapped) (u : W) :=
    match a with
    | inl c => ∃ op, move producer c σ op u ∧ act = prepare_delivery σ.2 op
    | inr (c,e,t) => σ.2 = None ∧ ∃ next, deliver d t σ.1 next u ∧ act = finish_delivery c e next
    end.

  Definition delivering : participant W Id E Label code K :=
    Participant (λ k f xs, inl (launch producer k f xs))
      delivery_move (λ k r, inl (restore producer k r)).
End Delivery.
