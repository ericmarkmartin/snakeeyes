From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackRuns
  StackProgram FrameTrace BlockControl Normalize NormalizeRuns SavedGlobalModel SavedGlobalGraph
  SavedGlobalProgram SavedGlobalSupport RelayBinding RelayTyping RelaySafety ParameterCall
  ParameterStack ParameterReport RelayParameters.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
Local Notation python := (block_participant binding_api (λ k, normalize_body (relay_bodies k))).
Local Notation start c := (start_packet report_code (outer_packet c)).
Local Notation loans c := (packet_function (outer_packet c) :: parameter_inputs (outer_packet c)).

Lemma outer_packet_roots w c : Forall (live (binding_heap w)) (relay_captures ++ loans c).
Proof.
  apply Forall_app. split; first apply relay_captures_live.
  have H3 : live (binding_heap w) 3 by exists (global_plain [4;11]).
  have H12 : live (binding_heap w) 12 by exists (global_plain []).
  have H13 : live (binding_heap w) 13 by exists (global_plain []).
  have H10 : live (binding_heap w) 10 by exists (global_plain [9;11]).
  destruct c; repeat (constructor; [first [exact H10|exact H3|exact H12|exact H13]|]); done.
Qed.

Theorem outer_packet_safe c w :
  adequate (Λ:=stack_language relay_lowered) NotStuck (start c) (w,None)
    (λ r σ, (r,σ.1) = outer_expected c w ∧ σ.2 = pending r ∧
      heap_closed (binding_heap σ.1) ∧
      Forall (live (binding_heap σ.1)) (exit_identity r :: loans c)).
Proof.
  destruct (graph_parameter_safe relay_lowered relay_calls binding_strings outer_declaration
    (reserved_report 7) report_code binding_heap resources relay_extra (outer_packet c) w
    relay_captures (outer_valid c w) (binding_closed w) (outer_packet_roots w c)
    ltac:(by iIntros (γ) "H _ Hcap"; iFrame)
    ltac:(intros Hinv γ δ; apply relay_call_spec)
    ltac:(intros Hinv γ δ; apply (reserve_argument_error relay_dispatch python 7);
      [intros v; by exists (global_plain [])|by iIntros (u) "$"])) as [Hdone Hsteps].
  constructor; last done. intros rest σ r Hrun.
  destruct (Hdone rest σ r Hrun) as (He & Hcall & Hheap & Hlive).
  apply (outer_parameter_effect c w) in Hcall as [Hr Hσ]. split; last done.
  by rewrite Hr Hσ -surjective_pairing.
Qed.

Theorem outer_packet_exact c w r u :
  stack_terminates relay_lowered (start c) (w,None) r u <->
    r = (outer_expected c w).1 ∧ u = (outer_expected c w).2.
Proof.
  rewrite (packet_execution relay_lowered relay_calls (reserved_report 7) report_code).
  - by apply outer_parameter_effect.
  - intros f xs v out after. by apply (normalized_calls binding_api relay_bodies relay_dispatch
      (callbacks (reject_call 7)) relay_analyzed).
  - intros q _ v out after. by apply (report_code_execution relay_dispatch python 7).
Qed.

(* The same exception identity reaches the caller along both paths.
   Only the valid call reaches the descriptor that edits the global. *)
Example error_order :
  stack_terminates relay_lowered (start RepeatedName) (PickAndRaise,None)
    (Raised 7) PickAndRaise ∧
  stack_terminates relay_lowered (start NamedArgument) (PickAndRaise,None)
    (Raised 7) EchoInstalled.
Proof. by split; apply outer_packet_exact. Qed.
