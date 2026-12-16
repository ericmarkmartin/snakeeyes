From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Methods VectorArguments VectorCall StackCall.
From SnakeEyes.Iris Require Import Contract Loan Ownership Publication Methods ItemCalls
  VectorArguments MethodLookup VectorForward VectorDispatch StackReserve ArgumentStack
  StackEntry StackExport.
From SnakeEyes.CAPI Require Import Binding ObjectCall BuildValue VariadicCalls ArgumentStack.

Section Link.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable rest : W -> option E -> iProp Σ.
  Variable receive owned : loc -> Id -> iProp Σ.
  Variable read : binding Σ loc Id.
  Variable publish : binding Σ (api_result Id E) val.
  Local Notation runtime := (vector_runtime γ (heap_of v) rest).
  Local Notation hold := (root γ).
  Local Notation entry := (binding Σ (Id * vector_args Id) (api_result Id E)).
  Local Notation resolves := (loan_spec runtime (live receive) hold read).
  Local Notation publishes := (publication_spec runtime hold pointer_value owned publish).
  Local Notation api := (stack_api v mem runtime receive owned).

  (* Implementation proof obligation at a fixed typed import. The C
     call includes its sentinel. The logical reader only consumes the
     preceding words. The continuation gets the physical return value. *)
  Definition links kind (worker : entry) arity fn : iProp Σ :=
    (□ ∀ args Φ, ⌜length args = arity⌝ -∗
      run (raw_call kind worker read publish) args Φ -∗
      WP with_sentinel fn args {{ Φ }})%I.

  Lemma bind kind worker arity fn :
    resolves -∗ stack_service v mem runtime hold kind worker -∗ publishes -∗
    links kind worker arity fn -∗ api kind arity fn.
  Proof.
    iIntros "#Hread #Hservice #Hpublish #Hbody !> %Hsafe".
    iPoseProof (export_stack γ v mem rest kind worker (live receive) read publish
      pointer_value owned arity with "Hread Hservice Hpublish") as "#H".
    iIntros "!>" (args loans w Hvalid) "Hl Hw".
    iApply ("Hbody" $! args.*1 _ with "[]").
    - iPureIntro. by rewrite length_fmap; apply Hvalid.
    - by iApply ("H" $! args loans w with "[//] Hl Hw").
  Qed.

  Variable area : nat -> iProp Σ.
  Variable buf : buffers Σ E.
  Variable call : entry.
  Local Notation allocate := (acquire_spec mem runtime area buf).
  Local Notation release := (free_spec mem runtime area buf).
  Local Notation service := (flat_vector_spec v runtime hold None FunctionEntry call).

  Theorem function_api arity fn :
    resolves -∗ allocate -∗ release -∗ service -∗ publishes -∗
    links FunctionEntry (buffer_call buf call) arity fn -∗ api FunctionEntry arity fn.
  Proof.
    iIntros "Hread Hget Hfree Hcall Hpublish Hbody".
    iApply (bind with "Hread [Hget Hfree Hcall] Hpublish Hbody").
    by iApply (dispatch_service with "Hget Hfree Hcall").
  Qed.

  Variable lookup : binding Σ (Id * Id) (api_result (Id * bool) E).
  Variable drop : binding Σ (method_target Id) unit.

  Theorem method_api arity fn :
    resolves -∗
    item_call_spec runtime hold hold (found_ref hold) (lookup_method v) lookup -∗
    allocate -∗ release -∗ service -∗
    target_drop_spec (methods v) runtime (λ t, hold (method_function t)) drop -∗
    publishes -∗ links MethodEntry (method_call buf call lookup drop) arity fn -∗
    api MethodEntry arity fn.
  Proof.
    iIntros "Hread Hlookup Hget Hfree Hcall Hdrop Hpublish Hbody".
    iPoseProof (dispatch_service γ v mem rest area buf call with "Hget Hfree Hcall") as "Hrun".
    iApply (bind with "Hread [Hlookup Hrun Hdrop] Hpublish Hbody").
    iApply (implement_method with "Hlookup Hrun Hdrop []"). iApply positional_reentry.
  Qed.
End Link.
