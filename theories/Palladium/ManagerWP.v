From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseWP ManagerControl.

Section Manager.
  Context {State Id A E : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Variable jobs : manager_jobs State Id A E.
  Variable δ : gname.
  Local Notation release := (job_binding δ (release_job jobs)).
  Local Notation lookup := (job_binding δ (lookup_job jobs)).
  Local Notation enter := (job_binding δ (enter_job jobs)).
  Local Notation execute := (job_binding δ (block_job jobs)).
  Local Notation exit := (job_binding δ (exit_job jobs)).
  Local Notation test := (job_binding δ (verdict_job jobs)).
  Local Notation restore := (job_binding δ (restore_job jobs)).
  Local Notation protocol := (context_binding (enter_binding (capture_binding release lookup)
    enter release) execute (leave_binding release exit test restore)).
  Local Notation machine := (phase_machine manager_answer (manager_work jobs) next_manager).

  Local Tactic Notation "step_manager" uconstr(phase) :=
    iApply (wp_phase_job manager_answer (manager_work jobs) next_manager δ phase);
    iApply (sequential_wand with "H").

  Lemma wp_manager_leave g r Φ :
    run (leave_binding release exit test restore) (g,r) Φ -∗
    job_wp δ (manager_part jobs (CallExit g r)) Φ.
  Proof.
    iIntros "H".
    step_manager (CallExit g r). iIntros (reply) "H".
    destruct r as [a|e],reply as [obj|err].
    - step_manager (ReleaseExit g obj a). iIntros ([]) "H".
      step_manager (ReleaseReply obj a). iIntros ([]) "H".
      by iApply (sequential_done machine δ).
    - step_manager (DropOnError g err). iIntros ([]) "H".
      by iApply (sequential_done machine δ).
    - step_manager (TestReply g e obj). iIntros (b) "H".
      step_manager (RestoreScope g e b). iIntros ([]) "H".
      by iApply (sequential_done machine δ).
    - step_manager (RestoreScope g e (Raised err)). iIntros ([]) "H".
      by iApply (sequential_done machine δ).
  Qed.

  (* Each case consumes exactly one matching primitive from the
     existing binding. The machine exposes the order of releases. *)
  Theorem wp_manager x Φ :
    run protocol x Φ -∗ job_wp δ (manager_program jobs x) Φ.
  Proof.
    iIntros "H".
    step_manager (BindEnter x). iIntros ([f|e]) "H".
    - step_manager (BindExit x f). iIntros ([g|e]) "H".
      + step_manager (DropManager x (Returned (f,g))). iIntros ([]) "H".
        step_manager (CallEnter f g). iIntros ([v|e]) "H".
        * step_manager (ExecuteBlock g v). iIntros (r) "H".
          by iApply (wp_manager_leave g r).
        * step_manager (DropOnError g e). iIntros ([]) "H".
          by iApply (sequential_done machine δ).
      + step_manager (DropUnusedEnter x f e). iIntros ([]) "H".
        step_manager (DropManager x (Raised e)). iIntros ([]) "H".
        by iApply (sequential_done machine δ).
    - step_manager (DropManager x (Raised e)). iIntros ([]) "H".
      by iApply (sequential_done machine δ).
  Qed.

  Context {W Slot : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable active : E -> iProp Σ.
  Variable body : Id -> effect W A E.
  Variable carry : A -> iProp Σ.

  (* Only the individual operations need runtime proofs. Neither
     progress nor ownership of the manager is assumed as a whole. *)
  Theorem implement_manager_program :
    method_spec model runtime hold lookup -∗
    discard_spec model runtime hold release -∗
    invoke_enter_spec model runtime hold enter -∗
    body_spec runtime hold body carry execute -∗
    invoke_exit_spec model runtime hold active exit -∗
    test_exit_spec model runtime hold active test -∗
    finish_spec (A:=A) model runtime hold active restore -∗
    context_spec model runtime hold body carry (job_binding δ (manager_program jobs)).
  Proof.
    iIntros "#Hl #Hd #He #Hb #Hx #Ht #Hr".
    iPoseProof (implement_manager model runtime hold active body carry lookup release
      enter execute exit test restore with "Hl Hd He Hb Hx Ht Hr") as "#H".
    iIntros "!>" (x w) "Hx' Hw". iApply wp_manager. by iApply ("H" with "Hx' Hw").
  Qed.
End Manager.
