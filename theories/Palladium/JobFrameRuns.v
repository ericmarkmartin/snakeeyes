From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Lockstep SequentialEmbedding StackWP Phases.
From SnakeEyes.Runtime Require Import CallExecution.
From SnakeEyes.Palladium Require Import SequentialRuns PhaseRuns StackRuns JobFrame.

Section Execution.
  Context {W Id E Frame Native R C K Label : Type}.
  Local Notation state := (W * option E)%type.
  Variable p : procedures W Id E Frame Native C K.
  Variable job : Label -> Id -> list Id -> sequential_job state R.
  Variable reply : R -> api_result Id E.
  Variable bind : task_embedding p job reply.
  Local Notation seq := (stack_sequence p).
  Variable key : Label.
  Variable f : Id.
  Variable xs : list Id.
  Local Notation j := (job key f xs).
  Local Notation m := (job_machine j).
  Local Notation embed := (task_stack p job reply bind key f xs).
  Local Notation run := (completes_in seq).

  (* The inner computation runs while every suspended caller is
     preserved. One extra step hands the result to that exact stack. *)
  Theorem task_cost ks n σ out τ :
    run n (embed ks (job_start j)) σ out τ <->
      ∃ answer u k l, n = k + S l ∧
        completes_in m k (job_start j) σ answer (u,pending (reply answer)) ∧
        run l (Returning (reply answer) ks) (u,pending (reply answer)) out τ.
  Proof.
    rewrite (completes_bind _ _ _ (task_context p job reply bind key f xs ks)).
    have Hvalue : ∀ answer, result_of m (result_term m answer) = Some answer :=
      to_of_val (Λ:=sequential_language m).
    split.
    - intros (answer & mid & k & [|l] & -> & Hjob & Hrest); first by inversion Hrest.
      apply completes_more in Hrest as (q & v & Hstep & Hnext).
      apply (executing_step p) in Hstep as (act & u & Hmove & -> & ->).
      apply (task_result p job reply bind key f xs _ _ _ _ _ (Hvalue answer))
        in Hmove as [-> ->].
      by exists answer,u,k,l.
    - intros (answer & u & k & l & -> & Hjob & Hrest).
      exists answer,(u,pending (reply answer)),k,(S l). split; first done. split; first done.
      apply completes_more. exists (Returning (reply answer) ks),(u,pending (reply answer)).
      split; last done. apply (executing_step p). exists (Respond (reply answer)),u.
      split; last done. by apply (task_result p job reply bind key f xs _ _ _ _ _ (Hvalue answer)).
  Qed.

  Lemma task_run σ out after :
    body_run p (install_code bind (task_start job key f xs)) σ out after <->
      ∃ answer, job_finishes j σ answer (after,pending out) ∧ reply answer = out.
  Proof.
    have Hstack : stack_terminates p (embed [] (job_start j)) σ out after <->
        body_run p (install_code bind (task_start job key f xs)) σ out after.
    { rewrite stack_termination. split.
      - by intros (r & u & Hrun & -> & ->).
      - intros Hrun. by exists out,after. }
    rewrite -Hstack. split.
    - intros [n Hrun]. apply (task_cost [] n) in Hrun as
        (answer & u & k & [|l] & -> & Hjob & Hnext); first by inversion Hnext.
      apply completes_more in Hnext as (q & v & Hstep & Hlast).
      apply (returning_step p) in Hstep as [-> ->].
      apply (completes_value seq) in Hlast as [_ [He [= Hw _]]].
      subst u out. exists answer. split; last done. by exists k.
    - intros (answer & [k Hjob] & <-). exists (k + 2).
      apply (task_cost []). exists answer,after,k,1. split; first done. split; first done.
      apply completes_more. exists (CallStack.Finished (reply answer)),(after,pending (reply answer)).
      split; [apply FinishBody|constructor].
  Qed.

End Execution.

Definition native_tag {Frame Native} (key : option Native) : destination Frame Native :=
  match key with Some k => NativeEntry k | None => OtherEntry end.

Section Applications.
  Context {W Id E Frame Native R C K : Type}.
  Local Notation state := (W * option E)%type.
  Variable choose : Id -> list Id -> W -> destination Frame Native.

  Theorem task_call (job : Frame -> Id -> list Id -> sequential_job state R)
      (reply : R -> api_result Id E) (native : participant W Id E (option Native) C K)
      key f xs w out after :
    let p := mixed choose (job_participant job reply) native in
    choose f xs w = PythonFrame key ->
    call (stack_semantics p) f xs w out after <->
      ∃ answer, job_finishes (job key f xs) (w,None) answer (after,pending out) ∧ reply answer = out.
  Proof.
    intros p Hsel. rewrite (call_selected (stack_semantics p) f xs w _ Hsel).
    apply (task_run p job reply (python_jobs choose job reply native)).
  Qed.

  Theorem native_task_call (python : participant W Id E Frame C K)
      (job : option Native -> Id -> list Id -> sequential_job state R)
      (reply : R -> api_result Id E) key f xs w out after :
    let p := mixed choose python (job_participant job reply) in
    choose f xs w = native_tag key ->
    call (stack_semantics p) f xs w out after <->
      ∃ answer, job_finishes (job key f xs) (w,None) answer (after,pending out) ∧ reply answer = out.
  Proof.
    intros p Hsel. rewrite (call_selected (stack_semantics p) f xs w _ Hsel).
    destruct key; apply (task_run p job reply (native_jobs choose python job reply)).
  Qed.
End Applications.
