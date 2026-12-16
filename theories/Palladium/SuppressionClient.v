From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import ContextManager.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseWP AfterSuppression
  ManagerStack GetterHeap ManagerHeap ManagerMethod SuppressionWP SuppressionResult.

(* A client of the public context contract. The two jobs may use any
   private state and different implementations of this same contract. *)
Section Client.
  Context {State : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Local Notation result := (bool * api_result (completion nat) nat)%type.
  Variable c : manager_case.
  Local Notation model := (stack_context (manager_program_at c) outer_scope (manager_config c)).
  Local Notation body := (stack_block (manager_program_at c) outer_scope 7).
  Variable runtime : access_state -> option nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.

  Definition manager_client_post (r : result) :=
    (⌜r = twice_result c⌝ ∗ completion_resources hold r.2 ∗
      runtime Replaced (pending r.2) ∗ if r.1 then emp else hold 2)%I.

  Variable δ : gname.
  Variable left right : nat -> sequential_job State (api_result (completion nat) nat).
  Local Notation spec job := (context_spec model runtime hold body hold (job_binding δ job)).

  Theorem manager_client :
    spec left -∗ spec right -∗ hold 2 -∗ hold 2 -∗ runtime (Installed false) None -∗
    job_wp δ (after_suppression (left 2) (right 2)) manager_client_post.
  Proof.
    iIntros "Hleft Hright H1 H2 Hw".
    iPoseProof (wp_two_blocks δ model runtime hold hold body body left right
      2 2 (Installed false) with "Hleft Hright H1 H2 Hw") as "Hrun".
    iApply (sequential_wand with "Hrun").
    iIntros (r) "H". iDestruct "H" as (u Hrun) "H".
    apply (twice_effect c) in Hrun as [Hr ->]. iSplit; done.
  Qed.
End Client.
