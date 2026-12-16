From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameOperands FrameSteps FutureFrame ServiceUse ServicePass ServiceFrame.

Section Operands.
  Context {W Id : Type}.
  Variable full small : expression_runtime W Id.
  Variable calls : positional W Id Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation check := (path_services full small calls table inputs).

  Lemma path_local stack i code w v :
    inputs !! i = Some v ->
    check (v :: stack) code w ->
    check stack (ReadLocal i :: code) w.
  Proof.
    intros Hi Hrest. split; first done. intros u after Hrun.
    change (option_effect (E:=Id) (inputs !! i) w (Returned u) after) in Hrun.
    rewrite Hi in Hrun. by destruct Hrun as [[= ->] ->].
  Qed.

  Lemma path_request f xs stack code w :
    (∀ y t, calls f xs w (Returned y) t ->
      check (ObjectValue y :: stack) code t) ->
    check (request_operands f xs stack) (InvokeObject (length xs) :: code) w.
  Proof.
    intros Hrest. split; first by intros []. intros v t Hrun.
    rewrite request_effect operands_decoded lift_value_exact in Hrun.
    destruct Hrun as ([y|e] & Hcall & Htag); last done. injection Htag as ->.
    have Hlen : arity (InvokeObject (length xs)) = length (rev (ObjectValue <$> (f :: xs)))
      by rewrite length_rev length_fmap.
    rewrite /request_operands Hlen drop_app_length. by apply Hrest.
  Qed.

  (* Restart the executable scan on any suffix, using the identities
     actually produced by the prefix, including a completed callback. *)
  Lemma path_scan allow stack code w uses :
    service_scan table inputs code (Some <$> stack) = Some uses ->
    forallb allow uses = true ->
    path_services full (restrict_runtime allow full) calls table inputs stack code w.
  Proof.
    intros Hscan Hall. apply serviced_path. exists (Some <$> stack), uses.
    split; last by rewrite -enabled_forall. clear Hscan. induction stack; first constructor.
    constructor; done.
  Qed.
End Operands.
