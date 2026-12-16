From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import Lockstep StackWP SequentialRuns Phases PhaseRuns
  PrimitiveJob StageJob ManagerJobs ManagerStackRuns.

(* A lexical caller with an ordered list of already evaluated requests.
   Retain every successful result in a new local, newest first. The
   first exception terminates the program with the earlier locals
   intact. On success the caller returns its distinguished input x. *)
Module Held.
  Definition request (Id : Type) := (Id * list Id)%type.
  Definition answer (Id E : Type) := (list Id * api_result Id E)%type.
  Definition status {Id E} (out : answer Id E) := pending out.2.

  Fixpoint inputs {Id} (calls : list (request Id)) : list Id :=
    match calls with [] => [] | (f,xs)::more => f::(xs ++ inputs more) end.

  Section Meaning.
    Context {W Id E : Type}.
    Variable invoke : positional W Id E.
    Variable x : Id.

    Fixpoint execute (calls : list (request Id)) (saved : list Id)
        (w : W) (out : answer Id E) (after : W) : Prop :=
      match calls with
      | [] => out = (saved,Returned x) ∧ after = w
      | (f,xs)::more => ∃ r t, invoke f xs w r t ∧
          match r with
          | Raised e => out = (saved,Raised e) ∧ after = t
          | Returned y => execute more (y::saved) t out after
          end
      end.

    Fixpoint evaluations (calls : list (request Id)) :=
      match calls with
      | [] => succeed (W:=W) (E:=E) x
      | (f,xs)::more => chain (invoke f xs) (λ _,evaluations more)
      end.

    Lemma forget calls saved w r t :
      (∃ locals, execute calls saved w (locals,r) t) <-> evaluations calls w r t.
    Proof.
      induction calls as [|[f xs] more IH] in w,saved |- *; cbn [execute evaluations].
      - split; [by intros (ys & [= -> ->] & ->)|intros [-> ->]; by exists saved].
      - split.
        + intros (locals & [y|e] & u & Hrun & Htail).
          * exists (Returned y),u. split; first done. apply (IH (y::saved) u). by exists locals.
          * destruct Htail as [[= -> ->] ->]. by exists (Raised e),u.
        + intros ([y|e] & u & Hrun & Htail).
          * apply (IH (y::saved) u) in Htail as (locals & Hnext).
            by exists locals,(Returned y),u.
          * destruct Htail as [-> ->]. by exists saved,(Raised e),u.
    Qed.
  End Meaning.

  Definition route {Id E} (saved : list Id) (out : api_result Id E) : answer Id E + Id :=
    match out with Returned y => inr y | Raised e => inl (saved,Raised e) end.

  Section Machine.
    Context {W Id E Frame Native C K : Type}.
    Variable p : procedures W Id E Frame Native C K.
    Variable x : Id.
    Local Notation state := (W * option E)%type.
    Local Notation op := (call (stack_semantics p)).

    Definition ready (saved : list Id) : sequential_job state (answer Id E) :=
      Job (primitive_machine (λ _ _ _,False)) (Some (saved,Returned x)).

    Fixpoint job (calls : list (request Id)) saved : sequential_job state (answer Id E) :=
      match calls with
      | [] => ready saved
      | (f,xs)::more =>
          stage_job (Job (stack_sequence p) (Dispatching f xs []))
            (λ y,job more (y::saved)) (route saved)
      end.

    Theorem job_exact calls saved w :
      job_effect (job calls saved) w None (execute op x calls saved w) status.
    Proof.
      induction calls as [|[f xs] more IH] in saved,w |- *; intros out σ.
      - split.
        + intros [n H].
          apply (completes_value (primitive_machine (λ (_ : state) (_ : answer Id E) _,False)))
            in H as [_ [<- <-]]. by exists w.
        + intros (t & (-> & ->) & ->). by exists 0; constructor.
      - cbn [job]. rewrite stage_finishes. split.
        + intros ([y|e] & mid & Hfirst & Hnext);
            apply (call_job_effect p f xs w) in Hfirst as (v & Hcall & ->).
          * apply (IH (y::saved) v) in Hnext as (u & Hrest & ->).
            exists u. split; last done. by exists (Returned y),v.
          * destruct Hnext as [-> ->]. exists v. split; last done. by exists (Raised e),v.
        + intros (u & ([y|e] & v & Hcall & Hnext) & ->).
          * exists (Returned y),(v,None). split.
            -- apply call_job_effect. by exists v.
            -- apply (IH (y::saved) v). by exists u.
          * destruct Hnext as [-> ->]. exists (Raised e),(v,Some e). split; last done.
            apply call_job_effect. by exists v.
    Qed.
  End Machine.
End Held.
