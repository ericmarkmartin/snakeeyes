From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack.

(* The implementation has no access to the outcomes of nested calls.
   Recover the specifications of the two native bodies from their
   steps, without assuming correctness or termination of Python code. *)
Section Callbacks.
  Context {W Id E Frame A B : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable python : participant W Id E Frame A B.
  Variable fallback : positional W Id E.
  Local Notation p := (mixed choose python (callbacks fallback)).
  Local Notation m := (stack_semantics p).
  Local Notation run c := (body_run p (inr c)).
  Local Notation signal := (command Id E (native_code Id E) unit).

  Lemma unfold_callback c σ out after :
    run c σ out after <->
    ∃ (act : signal) w, step_callback fallback c σ act w ∧
    match act with
    | Continue next err => run next (w,err) out after
    | Respond r => r = out ∧ w = after
    | Request f xs k => ∃ r mid, call m f xs w r mid ∧
        run (ForwardExit r) (mid,pending r) out after
    end.
  Proof.
    split.
    - intros Hbody. inversion Hbody as [c' s r u H|c' s qq u err r last H Hnext|
        c' s f xs k u v mid r last H Hcall Hresume]; subst;
        destruct H as ([q err'|g ys slot|reply] & Hstep & Hact); try discriminate.
      + injection Hact as <-. exists (Respond out), after. done.
      + injection Hact as -> ->. exists (Continue q err'), u. done.
      + injection Hact as <- <- ->. exists (Request f xs slot), u. split; [done|by exists v, mid].
    - intros ([q err|f xs k|r] & u & Hstep & H).
      + eapply (BodyNext _ _ _ (inr q) u err); last done. exists (Continue q err). done.
      + destruct H as (v & mid & Hcall & Hnext).
        eapply (BodyCall _ _ _ f xs (inr k) u v mid); [|exact Hcall|exact Hnext].
        exists (Request f xs k). done.
      + destruct H as [-> ->]. constructor. exists (Respond out). done.
  Qed.

  Lemma forward_exact w r out after :
    run (ForwardExit r) (w,pending r) out after <-> out = r ∧ after = w.
  Proof.
    rewrite unfold_callback. split.
    - intros (act & u & Hstep & H). inversion Hstep; subst. by destruct H as [-> ->].
    - intros [-> ->]. exists (Respond r), w. split; [constructor|done].
  Qed.

  Lemma native_echo_run f x w out after :
    enter m (NativeEntry Echo) f [x] w out after <-> succeed x w out after.
  Proof.
    change (run (EchoBody x) (w,None) out after <-> succeed x w out after).
    rewrite unfold_callback. split.
    - intros (act & u & Hstep & H). inversion Hstep; subst. by destruct H as [<- ->].
    - intros [-> ->]. exists (Respond (Returned x)), w. split; [constructor|done].
  Qed.

  Lemma native_relay_run f x w out after :
    enter m (NativeEntry Relay) f [x] w out after <-> call m x [] w out after.
  Proof.
    change (run (RelayBody x) (w,None) out after <-> call m x [] w out after).
    rewrite unfold_callback. split.
    - intros (act & u & Hstep & H). inversion Hstep; subst.
      destruct H as (r & mid & Hrun & Hrest). by apply forward_exact in Hrest as [-> ->].
    - intros Hr. exists (Request x [] tt), w. split; first constructor.
      exists out, after. split; [done|by apply forward_exact].
  Qed.

  Lemma native_external_run f xs w out after :
    enter m OtherEntry f xs w out after <-> fallback f xs w out after.
  Proof.
    change (run (ExternalBody f xs) (w,None) out after <-> fallback f xs w out after).
    rewrite unfold_callback. split.
    - intros (act & u & Hstep & H). inversion Hstep; subst. by destruct H as [-> ->].
    - intros Hr. exists (Respond out), after. split; [by constructor|done].
  Qed.

  Hypothesis unary : ∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x].

  Theorem executed_echo : unary_entry m (NativeEntry Echo) succeed.
  Proof.
    intros f xs w Hk. destruct (unary _ _ _ _ Hk) as [x ->].
    exists x. split; [done|by apply native_echo_run].
  Qed.

  Theorem executed_relay : unary_entry m (NativeEntry Relay) (relay m).
  Proof.
    intros f xs w Hk. destruct (unary _ _ _ _ Hk) as [x ->].
    exists x. split; [done|by apply native_relay_run].
  Qed.
End Callbacks.
