From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame.

(* In a fixed-arity fragment a malformed or unsupported call belongs
   to the fallback. The fallback may signal a Python exception or
   run another convention. It is never silently dropped. *)
Section Dispatch.
  Context `{EqDecision Name} {W Id Frame Native : Type}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Implicit Types (f : Id) (xs : list Id) (w : W).

  Definition checked_frames : call_semantics W Id Id Frame Native :=
    CallSemantics (λ f xs w,
      match resolve m f xs w with
      | PythonFrame key =>
          match lower_frame (bodies key) xs with
          | Some _ => PythonFrame key
          | None => OtherEntry
          end
      | k => k
      end) (enter m).

  Lemma checked_frame key f xs w :
    resolve checked_frames f xs w = PythonFrame key <->
    resolve m f xs w = PythonFrame key ∧ ∃ code, lower_frame (bodies key) xs = Some code.
  Proof.
    rewrite /checked_frames /=. destruct (resolve m f xs w) as [k|n|]; try naive_solver.
    destruct (lower_frame (bodies k) xs) as [code|] eqn:Hcode.
    - split; [intros [= <-]; split; [done|by exists code]|by intros [[= <-] _]].
    - split; first done. intros [[= <-] [code Hbad]]. congruence.
  Qed.

  Lemma checked_native target f xs w :
    resolve checked_frames f xs w = NativeEntry target <-> resolve m f xs w = NativeEntry target.
  Proof.
    rewrite /checked_frames /=. destruct (resolve m f xs w) as [key|n|]; try done.
    by destruct (lower_frame (bodies key) xs).
  Qed.

  Lemma checked_other f xs w :
    resolve m f xs w = OtherEntry -> resolve checked_frames f xs w = OtherEntry.
  Proof. by rewrite /checked_frames /=; intros ->. Qed.

  Lemma rejected_frame key f xs w :
    resolve m f xs w = PythonFrame key -> lower_frame (bodies key) xs = None ->
    resolve checked_frames f xs w = OtherEntry.
  Proof. by rewrite /checked_frames /=; intros -> ->. Qed.

  Lemma native_preserved target action :
    unary_entry m (NativeEntry target) action ->
    unary_entry checked_frames (NativeEntry target) action.
  Proof.
    intros Hentry f xs w Hsel. apply checked_native in Hsel. exact (Hentry _ _ _ Hsel).
  Qed.
End Dispatch.

Section Execution.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable body : expression_body Name Id.
  Variable fallback : positional W Id Id.

  (* Internal direct users such as a native relay can use the same
     check even when they have already selected a code object. *)
  Definition frame_or_fallback : positional W Id Id :=
    λ f xs, match lower_frame body xs with
    | Some _ => frame_execution body api xs
    | None => fallback f xs
    end.

  Lemma frame_accepted f xs code :
    lower_frame body xs = Some code ->
    frame_or_fallback f xs = frame_execution body api xs.
  Proof. by intros Hcode; rewrite /frame_or_fallback Hcode. Qed.

  Lemma frame_unsupported f xs :
    lower_frame body xs = None -> frame_or_fallback f xs = fallback f xs.
  Proof. by intros Hcode; rewrite /frame_or_fallback Hcode. Qed.
End Execution.
