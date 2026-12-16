From stdpp Require Import countable.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack Interop CallStack CallExecution
  ContextManager.
From SnakeEyes.Palladium Require Import StackWP Phases PhaseRuns StageJob PrimitiveJob
  ManagerControl ManagerJobs ManagerStack ManagerStackRuns VerdictResult.

Section Test.
  Context {W Id Frame Native C K : Type}.
  Local Notation state := (W * option Id)%type.
  Variable registry : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable select_method : Id -> (Id + bool).
  Variable classify : Id -> option bool.
  Variable bad : Id.
  Local Notation active e := (registry (push_frame (Some e) s)).
  Local Notation convert := (decode_verdict classify bad).

  (* A specialized bool slot or a known result, under evidence for
     this choice. There is no assumption that a missing __bool__
     automatically excludes __len__. *)
  Definition slot_test e obj :=
    match select_method obj with
    | inl f => checked_verdict classify bad (call (stack_semantics (active e)) f [obj])
    | inr b => succeed b
    end.

  Definition finish_test (raw : api_result Id Id) (σ : state) answer (τ : state) :=
    σ.2 = pending raw ∧ answer = convert raw ∧ τ = (σ.1,pending answer).

  Definition test_job (args : Id * Id) :=
    let '(e,obj) := args in
    match select_method obj with
    | inl f => bind_job (Job (stack_sequence (active e)) (Dispatching f [obj] []))
        (λ raw,primitive_job (finish_test raw))
    | inr b => primitive_job (perform_effect (succeed b))
    end.

  Theorem test_effect e obj w :
    job_effect (test_job (e,obj)) w None (slot_test e obj w) pending.
  Proof.
    unfold test_job, slot_test. destruct (select_method obj) as [f|b]; last apply primitive_effect.
    intros v τ. rewrite (bind_after _ _ _ _ _ _ (call_job_effect (active e) f [obj] w)).
    split.
    - intros (raw & u & Hrun & Hlast). apply primitive_run in Hlast as [_ [-> ->]].
      exists u. split; last done. apply checked_result. by exists raw.
    - intros (u & Htest & ->). apply checked_result in Htest as (raw & Hrun & ->).
      exists raw,u. split; first done. by apply primitive_run.
  Qed.
End Test.
