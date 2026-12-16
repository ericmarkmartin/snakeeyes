From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Phases StageJob ChainJob ManagerControl ManagerEntry
  StatementSlots.

(* Local updates accompany both returns and exceptions. In particular,
   if a nested "as x" succeeds and an exception escapes its suite,
   the enclosing exit can suppress the exception and resume with the
   nested value of x. *)
Section Source.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable body next : local_effect W Id A E.
  Variable old : option nat.
  Local Notation outcome := (local_result Id A E).

  Definition after_leave xs (result : api_result (completion A) E) w (out : outcome) t :=
    match result with
    | Returned (Completed a) => out = (xs,Returned a) ∧ t = w
    | Returned Suppressed => next xs w out t
    | Raised e => out = (xs,Raised e) ∧ t = w
    end.

  Definition run_bound saved xs w out t :=
    ∃ ys reason mid result ready current,
      body xs w (ys,reason) mid ∧
      leave_context model saved reason mid result ready ∧
      after_leave ys result ready current t ∧
      out = close_slots old current.

  Definition scoped_statement (acquire : effect W Id E) xs w out t :=
    ∃ setup u, chain acquire (enter_context model) w setup u ∧
      match setup with
      | Returned (saved,v) => run_bound saved (v::xs) u out t
      | Raised e => out = (xs,Raised e) ∧ t = u
      end.

  (* Every completion has the input layout. A successful assignment
     changes identities but cannot change the number of outer slots. *)
  Definition keeps_layout (step : local_effect W Id A E) :=
    ∀ xs w out t, step xs w out t -> length out.1 = length xs.

  Theorem scope_keeps_layout acquire xs w out t :
    keeps_layout body -> keeps_layout next ->
    scoped_statement acquire xs w out t -> length out.1 = length xs.
  Proof.
    intros Hb Hn ([[saved v]|e] & u & Hsetup & Hsteps); last by destruct Hsteps as [-> _].
    destruct Hsteps as (ys & r & mid & result & ready & current & Hbody & Hl & Hnext & ->).
    have He : length current.1 = length ys.
    { destruct result as [[a|]|err]; try by destruct Hnext as [-> _].
      by eapply Hn. }
    change (length (write_back old current.1).1 = length xs). rewrite write_back_size He.
    by rewrite (Hb _ _ _ _ Hbody : length ys = length (v::xs)).
  Qed.
End Source.

Section Operational.
  Context {State Id A E : Type}.
  Variable jobs : manager_jobs State Id A E.
  Local Notation outcome := (local_result Id A E).
  Variable body next : list Id -> sequential_job State outcome.
  Variable old : option nat.

  Definition resume_choice xs (r : api_result (completion A) E) : outcome + list Id :=
    match r with
    | Returned (Completed a) => inl (xs,Returned a)
    | Returned Suppressed => inr xs
    | Raised e => inl (xs,Raised e)
    end.
  Definition setup_choice xs (r : api_result (Id * Id) E) : outcome + (Id * list Id) :=
    match r with
    | Returned (saved,v) => inr (saved,v::xs)
    | Raised e => inl (xs,Raised e)
    end.

  Definition after_body saved (result : outcome) :=
    stage_job (manager_part jobs (CallExit saved result.2)) next (resume_choice result.1).
  Definition bound_job (pair : Id * list Id) :=
    map_job (bind_job (body pair.2) (after_body pair.1)) (close_slots old).
  Definition scope_job (header : sequential_job State (api_result Id E)) xs :=
    stage_job (chain_job header (activation jobs)) bound_job (setup_choice xs).
End Operational.
