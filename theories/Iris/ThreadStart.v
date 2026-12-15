From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadStart.
From SnakeEyes.Iris Require Import Contract.

Section Launch.
  Context {Σ : gFunctors} {Native F A V : Type}.
  Variable profile : id_profile.
  Variable ident : worker_id Native -> Z.
  Variable encoded : V -> Z -> Prop.
  Variable ready : iProp Σ.
  Variable detached finished : worker_id Native -> iProp Σ.
  Variable issued : worker_id Native -> F -> A -> iProp Σ.
  Variable execute : binding Σ (worker_id Native * F * A) unit.
  Implicit Types (f : F) (a : A) (P : iProp Σ) (w : worker_id Native) (v : V).

  (* One invocation owns the payload. It runs with the new worker's
     detached state and must account for that state on normal return. *)
  Definition callback f a P : iProp Σ :=
    (∀ w, detached w -∗ P -∗ run execute (w,f,a) (λ _, finished w))%I.

  Definition job w f a : iProp Σ :=
    (detached w ∗ ∃ P, callback f a P ∗ P)%I.

  Lemma execute_job w f a :
    job w f a -∗ run execute (w,f,a) (λ _, finished w).
  Proof.
    iIntros "[Hw H]". iDestruct "H" as (P) "[Hcallback HP]".
    iApply ("Hcallback" with "Hw HP").
  Qed.

  Definition launch_post f a P v : iProp Σ :=
    (ready ∗ ∃ out, ⌜reportable ident profile out⌝ ∗ ⌜encoded v (reported_id ident out)⌝ ∗
       match out with
       | None => callback f a P ∗ P
       | Some w => issued w f a
       end)%I.

  (* A receipt records submission. The task may already have finished
     by the time the caller observes the returned number. *)
  Definition start_spec (entry : binding Σ (F * A) V) : iProp Σ :=
    (□ ∀ f a P, ready -∗ callback f a P -∗ P -∗ run entry (f,a) (launch_post f a P))%I.

  Lemma start_failed f a P v :
    profile = ReservedFailure ->
    (forall id, encoded v id -> id = invalid_thread_id) ->
    launch_post f a P v -∗ ready ∗ callback f a P ∗ P.
  Proof.
    iIntros (Hpolicy Hfailed) "[$ H]". iDestruct "H" as (out Hcan Hret) "H".
    rewrite Hpolicy in Hcan.
    have -> := (proj1 (failure_code ident out Hcan)) (Hfailed _ Hret). done.
  Qed.

  Lemma start_succeeded f a P v :
    (forall id, encoded v id -> id <> invalid_thread_id) ->
    launch_post f a P v -∗ ready ∗ ∃ w, ⌜encoded v (ident w)⌝ ∗ issued w f a.
  Proof.
    iIntros (Hgood) "[$ H]". iDestruct "H" as (out Hcan Hret) "H".
    destruct out as [w|]; last by specialize (Hgood _ Hret).
    iExists w. iSplit; done.
  Qed.

  (* The external scheduler must separately establish the stop event.
     The ordinary partial-correctness postcondition excludes a return. *)
  Definition exit_spec (unwind_safe : worker_id Native -> iProp Σ)
      (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w, unwind_safe w -∗ detached w -∗ run entry tt (λ _, False))%I.

  Lemma exit_no_normal_return safe entry w (Φ : unit -> iProp Σ) :
    exit_spec safe entry -∗ safe w -∗ detached w -∗ run entry tt Φ.
  Proof.
    iIntros "#Hexit Hsafe Hw". iApply (run_wand with "(Hexit Hsafe Hw)").
    iIntros (u) "Hfalse". done.
  Qed.
End Launch.
