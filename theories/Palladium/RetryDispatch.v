From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack RetryOnce.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP RetryBinding.

Definition dispatch_input {Σ : gFunctors} {Id} (hold : Id -> iProp Σ)
    (a : Id * list Id) := (hold a.1 ∗ positional_refs hold a.2)%I.
Definition dispatch_start {Id E C K} (a : Id * list Id) : control Id E C K :=
  Dispatching a.1 a.2 [].

Section Dispatch.
  Context {W Id E Frame Native C K : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable p : procedures W Id E Frame Native C K.
  Variable m : call_semantics W Id E Frame Native.
  Variable δ : gname.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).
  Local Notation refs := (dispatch_input hold).
  Local Notation stack := (stack_sequence p).
  Local Notation invoke := (λ a : Id * list Id, call m a.1 a.2).
  Local Notation linked := (call_spec m shared hold (stack_call p δ)).

  (* Execute a linked invocation through its outermost return. Every
     operand is loaned, even if it occurs more than once or the result
     aliases one of the inputs. *)
  Theorem dispatch_loan :
    linked -∗
    loan_operation shared refs hold invoke (sequential_entry stack δ dispatch_start).
  Proof.
    iIntros "#Hcalls !>" ([f xs] w) "[Hf Hxs] Hstate".
    iPoseProof ("Hcalls" $! f xs w with "Hf Hxs Hstate") as "H".
    iApply ("H" $! []). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "((Hf & Hxs & Hr) & Ht & Hstate)".
    iApply (wp_finish p δ after with "Ht"). iIntros "Ht".
    iExists after. by iFrame.
  Qed.

  Variable release : E -> W -> W -> Prop.
  Local Notation entry := (retry_program_entry stack δ dispatch_start release).
  Local Notation twice := (λ f xs, retry_once (call m f xs) release).

  Theorem retry_dispatch :
    linked -∗ supports_release release runtime -∗
    item_call_spec shared hold (positional_refs hold) hold twice entry.
  Proof.
    iIntros "#Hcalls #Hrelease".
    iPoseProof (implements_machine_retry stack δ dispatch_start release runtime refs hold invoke
      with "[Hcalls] Hrelease") as "#Hretry".
    { by iApply dispatch_loan. }
    iIntros "!>" (f xs w) "Hf Hxs Hw".
    iApply (run_wand entry with "(Hretry [Hf Hxs] Hw)"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (after Hrun) "(((Hf & Hxs) & Hr) & Hw)".
    iExists after. by iFrame.
  Qed.
End Dispatch.
