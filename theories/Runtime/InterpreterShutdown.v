From Stdlib Require Import ssreflect.

(* Shared prefix of interpreter shutdown. Each step may block or
   reenter Python. Stopping execution and deleting states happen later. *)
Record shutdown_ops (W T I : Type) := ShutdownOps {
  begin_shutdown : T -> I -> W -> W -> Prop;
  wait_threads : T -> I -> W -> W -> Prop;
  finish_pending : T -> I -> W -> W -> Prop;
  run_at_exit : T -> I -> W -> W -> Prop
}.
Arguments ShutdownOps {W T I} _ _ _ _.
Arguments begin_shutdown {W T I} _.
Arguments wait_threads {W T I} _.
Arguments finish_pending {W T I} _.
Arguments run_at_exit {W T I} _.

Section Shutdown.
  Context {W T I : Type}.
  Variable ops : shutdown_ops W T I.
  Variable t : T.
  Variable i : I.
  Implicit Types (w after : W).

  Definition before_exit_handlers w after :=
    exists marked waited, begin_shutdown ops t i w marked /\
      wait_threads ops t i marked waited /\ finish_pending ops t i waited after.

  Definition shutdown w after :=
    exists ready, before_exit_handlers w ready /\ run_at_exit ops t i ready after.

  Lemma shutdown_stages w after :
    shutdown w after <->
      exists marked waited ready, begin_shutdown ops t i w marked /\
        wait_threads ops t i marked waited /\ finish_pending ops t i waited ready /\
        run_at_exit ops t i ready after.
  Proof.
    split.
    - intros (ready & (marked & waited & Hsteps) & Hexit).
      exists marked, waited, ready. by destruct Hsteps as (Hb & Hw & Hp).
    - intros (marked & waited & ready & Hb & Hw & Hp & Hexit).
      exists ready. split; last done. by exists marked, waited.
  Qed.

  (* For example the main interpreter's initialized flag can remain
     true throughout these calls, including the final callback pass. *)
  Lemma shutdown_invariant (P : W -> Prop) w after :
    (forall a b, P a -> begin_shutdown ops t i a b -> P b) ->
    (forall a b, P a -> wait_threads ops t i a b -> P b) ->
    (forall a b, P a -> finish_pending ops t i a b -> P b) ->
    (forall a b, P a -> run_at_exit ops t i a b -> P b) ->
    P w -> shutdown w after ->
    exists ready, before_exit_handlers w ready /\ P ready /\ run_at_exit ops t i ready after /\ P after.
  Proof.
    intros Hb Hw Hp He Hstart (ready & Hsteps & Hexit).
    exists ready. split; first done.
    destruct Hsteps as (marked & waited & Hbegin & Hwait & Hfinish).
    have Hready := Hp _ _ (Hw _ _ (Hb _ _ Hstart Hbegin) Hwait) Hfinish.
    split; first done. split; first done. exact (He _ _ Hready Hexit).
  Qed.
End Shutdown.
