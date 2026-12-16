From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Lockstep SequentialEmbedding StackWP Phases.

(* A callable can use a complete checked subprogram for its body.
   Keep the program counter and callee inputs in the outer machine.
   Every inner step is visible. There is no atomic evaluator for the
   body or oracle giving its result. The callee can have its own
   dispatch table and suspended returns inside the job. *)
Section Participant.
  Context {W Id E Frame R : Type}.
  Local Notation state := (W * option E)%type.
  Variable job : Frame -> Id -> list Id -> sequential_job state R.
  Variable reply : R -> api_result Id E.

  Inductive task_code : Type :=
    | InTask (key : Frame) (f : Id) (xs : list Id) (pc : job_code (job key f xs)).

  Definition task_start key f xs := InTask key f xs (job_start (job key f xs)).

  Definition task_step code (σ : state) (op : command Id E task_code Empty_set) u :=
    match code with
    | InTask key f xs pc =>
        let m := job_machine (job key f xs) in
        match result_of m pc with
        | Some answer => σ = (u,pending (reply answer)) ∧ op = Respond (reply answer)
        | None =>
            ∃ next err, advance m pc σ next (u,err) ∧ op = Continue (InTask key f xs next) err
        end
    end.

  Definition job_participant := Participant task_start task_step
    (λ (k : Empty_set) (_ : api_result Id E), match k with end).
End Participant.

Arguments InTask {W Id E Frame R} job key f xs pc.

(* The same machine can supply a Python body or a native entry.
   Embedding fixes the side of the sum once, including the absence
   of additional outer requests until the job is finished. *)
Record task_embedding {W Id E Frame Native R C K Label}
    (p : procedures W Id E Frame Native C K)
    (job : Label -> Id -> list Id -> sequential_job (W * option E) R)
    (reply : R -> api_result Id E) := TaskEmbedding {
  install_code : task_code job -> C;
  install_slot : Empty_set -> K;
  task_actions : ∀ c σ cmd u, progress_body p (install_code c) σ cmd u <->
    ∃ op, task_step job reply c σ op u ∧ cmd = map_command install_code install_slot op
}.
Arguments TaskEmbedding {W Id E Frame Native R C K Label p job reply} _ _ _.
Arguments install_code {W Id E Frame Native R C K Label p job reply} _ _.
Arguments task_actions {W Id E Frame Native R C K Label p job reply} _ _ _ _ _.

Definition python_jobs {W Id E Frame Native R C K}
    (choose : Id -> list Id -> W -> destination Frame Native)
    (job : Frame -> Id -> list Id -> sequential_job (W * option E) R)
    (reply : R -> api_result Id E)
    (native : participant W Id E (option Native) C K) :
    task_embedding (mixed choose (job_participant job reply) native) job reply :=
  TaskEmbedding (p:=mixed choose (job_participant job reply) native)
    (job:=job) (reply:=reply) inl inl (λ _ _ _ _, iff_refl _).

Definition native_jobs {W Id E Frame Native R C K}
    (choose : Id -> list Id -> W -> destination Frame Native)
    (python : participant W Id E Frame C K)
    (job : option Native -> Id -> list Id -> sequential_job (W * option E) R)
    (reply : R -> api_result Id E) :
    task_embedding (mixed choose python (job_participant job reply)) job reply :=
  TaskEmbedding (p:=mixed choose python (job_participant job reply))
    (job:=job) (reply:=reply) inr inr (λ _ _ _ _, iff_refl _).

Section Embedding.
  Context {W Id E Frame Native R C K Label : Type}.
  Local Notation state := (W * option E)%type.
  Variable p : procedures W Id E Frame Native C K.
  Variable job : Label -> Id -> list Id -> sequential_job state R.
  Variable reply : R -> api_result Id E.
  Variable bind : task_embedding p job reply.
  Local Notation seq := (stack_sequence p).
  Local Notation stack := (list K).
  Variable key : Label.
  Variable f : Id.
  Variable xs : list Id.
  Local Notation m := (job_machine (job key f xs)).
  Local Notation inside pc := (install_code bind (InTask job key f xs pc)).
  Definition task_stack (ks : stack) pc := Executing (Id:=Id) (E:=E) (inside pc) ks.

  Lemma task_context ks : sequential_context m seq (task_stack ks).
  Proof.
    constructor; first done.
    - intros pc σ next [u e] Hstep.
      have Hpc : result_of m pc = None.
      { eapply (val_stuck (Λ:=sequential_language m) _ _ [] _ _ []). done. }
      apply (executing_step p).
      exists (Continue (inside next) e),u. split; last done.
      apply (task_actions bind). exists (Continue (InTask job key f xs next) e). split; last done.
      cbn [task_step]. rewrite Hpc. by exists next,e.
    - intros pc σ q τ Hpc Hstep.
      apply (executing_step p) in Hstep as (cmd & u & Hprogress & -> & ->).
      apply (task_actions bind) in Hprogress as (op & Hmove & ->).
      cbn [task_step] in Hmove. rewrite Hpc in Hmove.
      destruct Hmove as (next & err & Hnext & ->). by exists next.
  Qed.

  Lemma task_result pc (σ : state) cmd u answer :
    result_of m pc = Some answer ->
    progress_body p (inside pc) σ cmd u <->
      σ = (u,pending (reply answer)) ∧ cmd = Respond (reply answer).
  Proof.
    intros Hpc. rewrite (task_actions bind). split.
    - intros (op & Hmove & ->). cbn [task_step] in Hmove.
      rewrite Hpc in Hmove. by destruct Hmove as [-> ->].
    - intros [-> ->]. exists (Respond (reply answer)). split; last done.
      cbn [task_step]. by rewrite Hpc.
  Qed.
End Embedding.
