From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Lookup HookOverride CallStack.
From SnakeEyes.Palladium Require Import ExpressionEffects StackWP StackRuns StackCallbacks
  StackCallbackGraph StackObservation.
From SnakeEyes.CAPI Require Import NativeFraming.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks MixedPrograms MixedRefinement MixedSafety.
From SnakeEyes.CPython Require Import VectorProbeInstance ProbeProgram ProbeInstallation ProbeAgreement.

Local Open Scope nat_scope.

Section Refinement.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hreader : reader_update (Σ:=mixed_Σ) model answer final.
  Local Notation high := (callback_program model).
  Local Notation low := (probe_program s model).
  Local Notation top := (Dispatching 13 [10;11] []).
  Section Installed.
    Variable start : state.
    Hypothesis Hinstall :
      reader_installation s (name_exception (λ _ : unit,7) answer) start.
    Local Notation initial := (((hook_start,log),start),None).
    Local Notation abstract := (stack_terminates high top (hook_start,None)).
    Local Notation concrete := (stack_terminates low top initial).
    Local Notation observe := (installed_observation s log answer final start).

    (* An abstract client may mention the whole updated hook world and
       the pending exception. Neither the route nor the address map is
       part of its statement. *)
    Theorem transfer_installed_probe P :
      adequate (Λ:=stack_language high) NotStuck top (hook_start,None) P ->
      adequate (Λ:=stack_language low) NotStuck top initial
        (λ r u, P r (u.1.1.1,u.2) ∧ observe r u).
    Proof.
      intros Hclient.
      destruct (installed_probe_safe s model log answer final start Hinstall Hreader) as [Hpost Hsafe].
      constructor; last done. intros threads u r Hrun.
      have H := Hpost threads u r Hrun. split; last done.
      destruct H as (Hr & Herr & Hworld & _). rewrite Herr.
      apply (stack_observe _ _ _ _ _ _ Hclient).
      apply (stack_relay_trace _ _ _ (proj1 Hreader)). by rewrite Hworld.
    Qed.

    (* Equality of reachable Python exits includes the final world.
       The witness retains the original native bytes and allocation
       records, without demanding identical temporary histories. *)
    Hypothesis Hspace : reader_space s start.
    Theorem installed_probe_exits r u :
      abstract r u <->
      ∃ τ, concrete r ((u,log),τ) ∧ τ.(st_fntbl) = start.(st_fntbl) ∧
        extends_heap start.(st_heap) τ.(st_heap).
    Proof.
      rewrite (stack_relay_trace _ _ _ (proj1 Hreader)).
      destruct (installed_probe_agrees s model log answer final start Hinstall Hspace Hreader) as [Hsafe Hrun].
      split; first by intros [-> ->].
      intros (τ & Hcomplete & _).
      destruct (stack_observe _ _ _ _ _ _ Hsafe Hcomplete) as (Hr & _ & Hu & _).
      split; first done. by injection Hu.
    Qed.

    Theorem install_reader r u :
      (∃ τ, stack_terminates (mixed_program handles symbols_here model) top
         (((hook_start,log),initial_c),None) r ((u,log),τ) ∧ restored symbols_here initial_c τ)
      <->
      ∃ τ, concrete r ((u,log),τ) ∧ τ.(st_fntbl) = start.(st_fntbl) ∧
        extends_heap start.(st_heap) τ.(st_heap).
    Proof.
      rewrite -installed_probe_exits. symmetry.
      exact (realize_relay handles symbols_here model log initial_c r u
        methods_linked initial_c_valid initial_c_space).
    Qed.
  End Installed.

  Local Notation start := (probe_start s).
  Local Notation initial := (((hook_start,log),start),None).
  Local Notation abstract := (stack_terminates high top (hook_start,None)).
  Local Notation concrete := (stack_terminates low top initial).
  Local Notation observe := (probe_observation s log answer final).

  Theorem transfer_probe P :
    adequate (Λ:=stack_language high) NotStuck top (hook_start,None) P ->
    adequate (Λ:=stack_language low) NotStuck top initial
      (λ r u, P r (u.1.1.1,u.2) ∧ observe r u).
  Proof. exact (transfer_installed_probe start (probe_installation s _) P). Qed.

  Theorem probe_exits r u :
    abstract r u <->
    ∃ τ, concrete r ((u,log),τ) ∧ τ.(st_fntbl) = start.(st_fntbl) ∧
      extends_heap (probe_heap s) τ.(st_heap).
  Proof. exact (installed_probe_exits start (probe_installation s _) (probe_available s) r u). Qed.

  Theorem install_probe r u :
    (∃ τ, stack_terminates (mixed_program handles symbols_here model) top
       (((hook_start,log),initial_c),None) r ((u,log),τ) ∧ restored symbols_here initial_c τ)
    <->
    ∃ τ, concrete r ((u,log),τ) ∧ τ.(st_fntbl) = start.(st_fntbl) ∧
      extends_heap (probe_heap s) τ.(st_heap).
  Proof. exact (install_reader start (probe_installation s _) (probe_available s) r u). Qed.
End Refinement.
