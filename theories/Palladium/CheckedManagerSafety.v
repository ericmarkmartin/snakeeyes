From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Phases PhaseWP HandlerAssets
  HandledProgram HandledSafety ReadDuringSafety ReaderManager ReaderManagerSafety CheckedVerdict
  CheckedManager CheckedManagerWP.

Local Open Scope nat_scope.

Section Verification.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable w : W.
  Variable mode : check_body.
  Variable t : handler_stack nat.
  Variable normal : bool.
  Variable old : nat.
  Variable caller : list nat.
  Local Notation Σ := (inspect_resources W).
  Local Notation work := (selected_work normal).

  Definition tested_safe :=
    probe_safety w (projected_verdict mode) t work old caller (tested_job impl mode t).

  Variable valid : W -> Prop.
  Hypothesis Hrun : ∀ v, valid v -> exact_reads impl v.
  Local Notation token δ := (machine_token (Σ:=Σ) (W:=W) (Id:=nat) δ).
  Hypothesis Hwp : ∀ `{!invGS Σ} δ s v err Φ, valid v -> token δ (v,err) -∗
    (token δ (v,err) -∗ Φ (visible_handler s)) -∗ job_wp δ (impl s) Φ.

  Theorem tested_verified :
    valid w -> probe_live t work old caller -> tested_safe.
  Proof.
    intros Hv Hlive. apply (probe_conclude w (projected_verdict mode) t work old caller valid _
      (tested_action impl mode t) Hv Hlive).
    - apply (tested_exact impl mode w (Hrun w Hv)).
    - by apply tested_runs.
    - intros Hinv γ η δ. by apply (tested_wp impl mode valid γ η δ Hrun (Hwp δ)).
  Qed.
End Verification.

Theorem logical_verdict_safe mode t normal old caller :
  probe_live t (selected_work normal) old caller ->
  tested_safe logical_reader tt mode t normal old caller.
Proof.
  intros Hlive. apply (tested_verified _ _ _ _ _ _ _ (λ _,True)); try done.
  - intros. apply logical_reader_exact.
  - intros. apply logical_reader_wp.
Qed.

Example selected_truth_paths :
  checked_answer (ReturnBoolean true) = Returned true ∧
  checked_answer (ReturnBoolean false) = Returned false ∧
  checked_answer ReturnActive = Raised 16 ∧
  checked_answer FailCheck = Raised 13.
Proof. by repeat split. Qed.
