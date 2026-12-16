From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantExtension ParticipantProjection.

Section Realization.
  Context {W V Id E Frame Native A B C K D L : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable stable : V -> V -> Prop.
  Variable room : V -> nat -> Prop.

  (* A witness per completed execution. A resource bound can depend on
     the path taken, including the depth of its nested native frames. *)
  Definition realizes_effect (action : effect V Id E) : effect W Id E :=
    λ w out u, ∃ n, ∀ v, view v = w -> valid v -> room v n ->
      ∃ t, action v out t ∧ view t = u ∧ stable v t.

  Variable steady : V -> V -> Prop.
  Variable put : V -> W -> V.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable original : participant W Id E Frame A B.
  Variable extended : participant V Id E Frame A B.
  Variable source : participant W Id E (option Native) C K.
  Variable target : participant V Id E (option Native) D L.
  Local Notation select' := (λ f xs v, choose f xs (view v)).
  Local Notation high := (stack_semantics (mixed choose original source)).
  Local Notation low := (stack_semantics (mixed select' extended target)).
  Local Notation requests := (λ f xs, realizes_effect (call low f xs)).

  Hypothesis Hvalid : ∀ v t, valid v -> stable v t -> valid t.
  Hypothesis Htrans : ∀ v u t, stable v u -> stable u t -> stable v t.
  Hypothesis Hsteady : ∀ v t, steady v t -> stable v t.
  Hypothesis Hput : ∀ v w, view (put v w) = w ∧ steady v (put v w).
  Hypothesis Hroom : ∀ v t n, stable v t -> room v n -> room t n.
  Hypothesis Hdown : ∀ v n m, n ≤ m -> room v m -> room v n.
  Hypothesis Hextension : participant_extension view steady original extended.

  Lemma realize_move c w e op u v :
    move original c (w,e) op u -> view v = w ->
    move extended c (v,e) op (put v u) ∧ stable v (put v u).
  Proof.
    intros Hmove <-. destruct (Hput v u) as [Hview Hfixed].
    split; last by apply Hsteady.
    apply (extended_move Hextension). by rewrite Hview.
  Qed.

  (* Sequential calls reuse the same private capacity. The stronger
     condition needed when a native invocation itself remains suspended
     belongs to the proof of that invocation. *)
  Lemma realize_host c σ out u :
    local_run original requests c σ out u ->
    realizes_effect (λ v, local_run extended (call low) c (v,σ.2)) σ.1 out u.
  Proof.
    induction 1 as [c [w e] out u H|c [w e] q z err out u H _ [n IH]|
      c [w e] f xs k z r mid out u H [n Hcall] _ [m IH]]; cbn [fst snd] in *.
    - exists 0. intros v Heq _ _.
      destruct (realize_move _ _ _ _ _ _ H Heq) as [Hop Hstable].
      exists (put v u). split; first by constructor. split; [apply Hput|done].
    - exists n. intros v Heq Hv Hn.
      destruct (realize_move _ _ _ _ _ _ H Heq) as [Hop Hstable].
      destruct (IH (put v z) (proj1 (Hput _ _)) (Hvalid _ _ Hv Hstable)
        (Hroom _ _ _ Hstable Hn)) as (t & Hrun & Hview & Ht).
      exists t. split; first by eapply LocalNext. split; first done.
      by eapply Htrans.
    - exists (Nat.max n m). intros v Heq Hv Hmax.
      destruct (realize_move _ _ _ _ _ _ H Heq) as [Hop Hstable].
      have Hstart := Hvalid _ _ Hv Hstable.
      have Hspace := Hroom _ _ _ Hstable Hmax.
      destruct (Hcall (put v z) (proj1 (Hput _ _)) Hstart
        (Hdown _ _ _ (Nat.le_max_l n m) Hspace)) as (t & Hsub & Hmid & Ht).
      destruct (IH t Hmid (Hvalid _ _ Hstart Ht)
        (Hroom _ _ _ Ht (Hdown _ _ _ (Nat.le_max_r n m) Hspace)))
        as (last & Hrest & Hview & Hlast).
      exists last. split.
      + eapply LocalRequest; [exact Hop|exact Hsub|].
        by rewrite (extended_restore Hextension).
      + split; first done. eapply Htrans; first exact Hstable. by eapply Htrans.
  Qed.

  Definition realizes_external := ∀ tag f xs w r u,
    choose f xs w = external_label tag ->
    local_entry source requests tag f xs w r u ->
    realizes_effect (local_entry target (call low) tag f xs) w r u.

  Theorem realize_participants :
    realizes_external ->
    ∀ f xs w out u, call high f xs w out u -> requests f xs w out u.
  Proof.
    intros Hnative. apply (call_induction choose original source requests).
    intros f xs w out u Hrun.
    have Hentry : realizes_effect (λ v, local_body extended target (call low)
        (start_mixed extended target (choose f xs w) f xs) (v,None)) w out u.
    { unfold local_dispatch in Hrun.
      destruct (choose f xs w) as [key|key|] eqn:Hsel.
      - cbn [start_mixed local_body]. rewrite (extended_launch Hextension).
        exact (realize_host _ (w,None) _ _ Hrun).
      - exact (Hnative (Some key) f xs w out u Hsel Hrun).
      - exact (Hnative None f xs w out u Hsel Hrun). }
    destruct Hentry as (n & IH). exists n. intros v Heq Hv Hn.
    destruct (IH v Heq Hv Hn) as (t & Hbody & Hview & Hstable).
    exists t. split; last done. apply completed_fixpoint.
    unfold local_dispatch. cbn [begin_body mixed]. by rewrite Heq.
  Qed.
End Realization.
