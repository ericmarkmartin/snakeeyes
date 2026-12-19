From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Lookup HookOverride RetainedHook CallStack.
From SnakeEyes.Palladium Require Import ExpressionEffects ExpressionHook StackWP StackRuns StackCallbacks StackCallbackGraph.
From SnakeEyes.CAPI Require Import NativeFraming.
From SnakeEyes.Examples.CFunctions Require Import MixedCallbacks MixedSafety.
From SnakeEyes.CPython Require Import VectorProbeInstance ProbeProgram ProbeInstallation
  ProbeAgreement ProbeRefinement ProbeTable.

Local Open Scope nat_scope.

(* Only the native installation changes. All paths still execute the
   reader on the same mixed stack and preserve the same Python roots. *)
Theorem checked_probe_returns s b log :
  installed_verified s (retained_lookup plain_hooks) log (Returned 6) retained_success
    (reader_table s b).
Proof.
  apply installed_probe_agrees.
  - apply reader_success_table.
  - apply reader_table_space.
  - apply reader_success.
Qed.

Theorem checked_probe_raises s log :
  installed_verified s (retained_lookup propagate_base) log (Raised tt) retained_error
    (reader_table s false).
Proof.
  apply installed_probe_agrees.
  - apply reader_error_table.
  - apply reader_table_space.
  - apply reader_failure.
Qed.

(* Quantify over all terminating Python-visible outcomes. The native
   heaps at the two exits have different allocations. Each contains
   its complete entry image and the original function table. *)
Definition reader_exit s model log (σ : state) r u :=
  ∃ τ, stack_terminates (probe_program s model) (Dispatching 13 [10;11] [])
    (((hook_start,log),σ),None) r ((u,log),τ) ∧
    τ.(st_fntbl) = σ.(st_fntbl) ∧ extends_heap σ.(st_heap) τ.(st_heap).

Lemma replace_reader s model log answer final σ r u :
  reader_update (Σ:=mixed_Σ) model answer final ->
  reader_installation s (name_exception (λ _ : unit,7) answer) σ ->
  reader_space s σ ->
  (reader_exit s model log (probe_start s) r u <-> reader_exit s model log σ r u).
Proof.
  intros H Hlinks Hroom. unfold reader_exit.
  rewrite -(installed_probe_exits s model log answer final H σ Hlinks Hroom).
  symmetry. exact (probe_exits s model log answer final H r u).
Qed.

Theorem replace_success_checker s b log r u :
  let model := retained_lookup plain_hooks in
  reader_exit s model log (probe_start s) r u <->
  reader_exit s model log (reader_table s b) r u.
Proof.
  exact (replace_reader s _ log _ _ _ r u reader_success
    (reader_success_table s b) (reader_table_space s b)).
Qed.

Theorem replace_error_checker s log r u :
  let model := retained_lookup propagate_base in
  reader_exit s model log (probe_start s) r u <->
  reader_exit s model log (reader_table s false) r u.
Proof.
  exact (replace_reader s _ log _ _ _ r u reader_failure
    (reader_error_table s) (reader_table_space s false)).
Qed.
