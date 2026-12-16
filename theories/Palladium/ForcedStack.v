From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Lockstep ForcedSteps StackWP.

(* Compose a trace by proving a unique command of the active
   participant. Dispatch and stack manipulation are deterministic. *)
Section Stack.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation trace := (forced (stack_sequence p)).

  Lemma force_dispatch f xs ks w n q τ :
    trace n (Executing (begin_body p (select p f xs w) f xs) ks) (w,None) q τ ->
    trace (S n) (Dispatching f xs ks) (w,None) q τ.
  Proof.
    intros H. eapply ForcedMore; last done. intros u υ. split.
    - by inversion 1.
    - intros [-> ->]. apply EnterBody.
  Qed.

  Lemma force_command c ks σ act after n q τ :
    unique_step (progress_body p) c σ act after ->
    trace n (transfer act ks) (after,indicator act) q τ ->
    trace (S n) (Executing c ks) σ q τ.
  Proof.
    intros Hact H. eapply ForcedMore; last done. intros u υ.
    cbn [advance stack_sequence]. rewrite executing_step. split.
    - intros (a & w & Hstep & -> & ->). by apply Hact in Hstep as [-> ->].
    - intros [-> ->]. exists act, after. split; last done. by apply Hact.
  Qed.

  Lemma force_resume k ks w out n q τ :
    trace n (Executing (resume_body p k out) ks) (w,pending out) q τ ->
    trace (S n) (Returning out (k :: ks)) (w,pending out) q τ.
  Proof.
    intros H. eapply ForcedMore; last done. intros u υ.
    exact (returning_step p out (k :: ks) w u υ).
  Qed.

  Lemma force_finish w out :
    trace 1 (Returning out []) (w,pending out) (CallStack.Finished out) (w,pending out).
  Proof.
    eapply ForcedMore; last constructor. intros u υ. exact (returning_step p out [] w u υ).
  Qed.
End Stack.

Section Mixed.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation p := (mixed choose python native).
  Local Notation trace := (forced (stack_sequence p)).

  Lemma force_python c ks σ act after n q τ :
    unique_step (move python) c σ act after ->
    trace n (transfer (map_command inl inl act) ks) (after,indicator act) q τ ->
    trace (S n) (Executing (inl c) ks) σ q τ.
  Proof.
    intros Hact H. eapply force_command with (act := map_command inl inl act)
      (after := after); last by rewrite indicator_map.
    intros a w. split.
    - intros (op & Hop & ->). by apply Hact in Hop as [-> ->].
    - intros [-> ->]. exists act. split; last done. by apply Hact.
  Qed.

  Lemma force_native c ks σ act after n q τ :
    unique_step (move native) c σ act after ->
    trace n (transfer (map_command inr inr act) ks) (after,indicator act) q τ ->
    trace (S n) (Executing (inr c) ks) σ q τ.
  Proof.
    intros Hact H. eapply force_command with (act := map_command inr inr act)
      (after := after); last by rewrite indicator_map.
    intros a w. split.
    - intros (op & Hop & ->). by apply Hact in Hop as [-> ->].
    - intros [-> ->]. exists act. split; last done. by apply Hact.
  Qed.
End Mixed.
