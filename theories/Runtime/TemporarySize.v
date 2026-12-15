From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length ContainerSize.

(* Read a temporary's payload size and retain the integer through
   cleanup. The release may reenter and change the world. *)
Section TemporarySize.
  Context {W O E : Type} {maximum : Z}.
  Variable view : container_view W O maximum.
  Variable kind : container_kind.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first : effect W O E.

  Definition sized w :=
    forall x mid, first w (Returned x) mid -> exists n, view kind mid x = Some n.
  Definition payload (x : O) : effect W (length_value maximum) E :=
    fun w out after => exists n, view kind w x = Some n /\ out = Returned n /\ after = w.
  Definition temporary_size := chain first (fun x => cleanup release x (payload x)).

  Lemma measured_at w x mid n after :
    effect_at first w (Returned x) mid ->
    view kind mid x = Some n ->
    (forall last, release x None mid last <-> last = after) ->
    sized w /\ effect_at temporary_size w (Returned n) after.
  Proof.
    intros Hfirst Hsize Hrelease. split.
    - intros y last Hrun. apply Hfirst in Hrun as [[= ->] ->]. by exists n.
    - eapply chain_success_at; first exact Hfirst.
      eapply cleanup_at; last exact Hrelease.
      intros out last. rewrite /payload. split.
      + intros (m & Hm & -> & ->). rewrite Hsize in Hm. by injection Hm as ->.
      + intros [-> ->]. by exists n.
  Qed.

  Lemma construction_error w e after :
    effect_at first w (Raised e) after ->
    sized w /\ effect_at temporary_size w (Raised e) after.
  Proof.
    intros Hfirst. split; last by eapply chain_error_at.
    intros x mid Hrun. apply Hfirst in Hrun as [He _]. discriminate.
  Qed.
End TemporarySize.
