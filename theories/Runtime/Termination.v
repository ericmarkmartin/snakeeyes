From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Text Embedding.

(* A request to the host, separate from any normal result of a call.
   The full int passed to exit can differ from the status observed
   later by the parent process. Reporting a fatal error can itself fail. *)
Inductive terminal :=
| RequestExit (status : Z)
| RequestAbort (message : text).

Section Exit.
  Context {W T I F : Type}.
  Variable m : embedding W T I F.

  (* Serialized embedding outside a running command-line driver. *)
  Definition exit_transition requested s w event next after :=
    exists failed, finalize m s w failed next after /\
      event = RequestExit (exit_code requested failed).

  Lemma exit_status requested s w event next after :
    exit_transition requested s w event next after ->
    event = RequestExit requested \/ event = RequestExit 120.
  Proof. by intros [[] [_ ->]]; [right|left]. Qed.

  Lemma dormant_exit requested stale settings w event next after :
    exit_transition requested (Dormant stale settings) w event next after <->
    event = RequestExit requested /\ next = Dormant stale settings /\ after = w.
  Proof.
    split.
    - by intros (failed & (-> & -> & ->) & ->).
    - intros (-> & -> & ->). by exists false.
  Qed.

  Lemma online_exit requested t i w event next after :
    exit_transition requested (Online t i) w event next after <->
    next = Dormant true (path_state m after) /\
    ((teardown m t i w false after /\ event = RequestExit requested) \/
     (teardown m t i w true after /\ event = RequestExit 120)).
  Proof.
    split.
    - intros ([] & [Hstop ->] & ->); split; try done; [right|left]; done.
    - intros [-> [[Hstop ->]|[Hstop ->]]]; [by exists false|by exists true].
  Qed.

  Lemma exit_not_abort requested s w msg next after :
    ~exit_transition requested s w (RequestAbort msg) next after.
  Proof. by intros [failed [_ Hbad]]. Qed.
End Exit.
