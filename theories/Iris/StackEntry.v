From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods VectorArguments VectorCall
  VariadicCalls ObjectArguments StackCall ArgumentStack.
From SnakeEyes.Iris Require Import Contract Effects EffectConsequence Argument Ownership Methods
  Realization RealizeEffects RealizeResult VectorArguments VectorCall ObjectArguments ObjectVector
  ArgumentStack VariadicCalls ItemCalls MethodLookup VectorForward VectorDispatch StackReserve.

Section Contracts.
  Context {Σ : gFunctors} {W Key Slot E Handle : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : Handle -> Id -> iProp Σ.

  Definition stack_arguments kind :=
    arguments_for runtime receive (eligible v kind) (invoke_stack v mem kind).

  Theorem restrict_local kind arity entry :
    stack_arguments kind arity entry -∗ object_arguments v runtime receive kind arity entry.
  Proof.
    iIntros "#H !>" (args loans w [Hcount [Hcover Hok]]) "Hl Hw".
    iPoseProof ("H" $! args loans w with "[] Hl Hw") as "Hcall".
    { iPureIntro. split; first done. split; [done|by apply allowed_eligible]. }
    iApply (run_effect_weaken with "Hcall").
    intros out after. by apply (small_stack v mem kind _ _ _ _ Hok).
  Qed.

  Corollary original_spec m kind arity entry :
    vectors m = v ->
    stack_arguments kind arity entry -∗ objects_spec m runtime receive kind arity entry.
  Proof.
    intros Hv. rewrite -(objects_exact _ _ _ _ _ _ _ Hv).
    apply restrict_local.
  Qed.
End Contracts.

Section Graph.
  Context {W Key Slot E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of v) rest).
  Local Notation receiver := (rooted_receiver γ).
  Local Notation params := (rooted_parameters γ (λ _ : list Id, (emp%I : iProp Σ))).

  (* An allocator need not preserve the world. A held argument is
     still live and ObjArgs carries no keyword names to revalidate. *)
  Lemma rooted_reservation : ⊢ reserve_reentry v mem runtime (root γ).
  Proof.
    iIntros "!>" (f a w mid [Hvalid _] _) "Ha Hw".
    iDestruct (vector_members_live γ (heap_of v) rest mid None None a with "Hw Ha") as %Hlive.
    iPureIntro. split; last done. apply valid_without_names in Hvalid as [Hempty _].
    apply valid_without_names. split; first done.
    rewrite /vector_members /vector_values Hempty /= !right_id_L in Hlive. done.
  Qed.

  Variable kind : vector_entry.
  Variable worker : binding Σ (Id * vector_args Id) (api_result Id E).
  Local Notation service := (stack_service v mem runtime (root γ) kind worker).
  Definition no_names :=
    reindex_binding worker (λ arg : Id * option Id * vector_args Id, (arg.1.1,arg.2)).

  Lemma rooted_service :
    service -∗ positional_service v runtime kind receiver params (route v mem kind)
      (rooted_binding γ no_names).
  Proof.
    iIntros "#Hservice !>" (h frame f xs w Hok) "[-> Hf] (-> & Ha & _) Hw".
    iPoseProof ("Hservice" $! f (VectorArgs xs []) w with "[//] Hf Ha Hw") as "H".
    iApply (run_wand worker with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Ha & $) Hw]".
    iExists after. by iFrame.
  Qed.

  Definition stack_entry := objargs γ kind no_names.

  Theorem expose_stack arity :
    service -∗ stack_arguments v mem runtime receiver kind arity stack_entry.
  Proof.
    iIntros "Hservice".
    iApply (expose_positional v runtime receiver kind positional_frame receiver params
      (eligible v kind) (route v mem kind) arity (rooted_binding γ no_names)
      with "[] [Hservice]").
    - done.
    - iApply prepare_roots.
    - by iApply rooted_service.
  Qed.

  Theorem realize_stack :
    realizable worker -> realizes_with stack_entry (success_refs (root γ)).
  Proof. intros Hworker. apply realize_objargs_with, realize_reindex. done. Qed.
End Graph.

Section Combined.
  Context {W Key Slot E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of v) rest).
  Local Notation hold := (root γ).
  Local Notation api := (stack_arguments v mem runtime (rooted_receiver γ)).
  Variable area : nat -> iProp Σ.
  Variable buf : buffers Σ E.
  Variable call : binding Σ (Id * vector_args Id) (api_result Id E).

  Lemma dispatch_service :
    acquire_spec mem runtime area buf -∗ free_spec mem runtime area buf -∗
    flat_vector_spec v runtime hold None FunctionEntry call -∗
    stack_service v mem runtime hold FunctionEntry (buffer_call buf call).
  Proof.
    iIntros "Hget Hfree Hcall".
    iApply (implement_buffer with "Hget Hfree [] Hcall"). iApply rooted_reservation.
  Qed.

  Theorem function_entry arity :
    acquire_spec mem runtime area buf -∗ free_spec mem runtime area buf -∗
    flat_vector_spec v runtime hold None FunctionEntry call -∗
    api FunctionEntry arity (stack_entry γ FunctionEntry (buffer_call buf call)).
  Proof.
    iIntros "Hget Hfree Hcall".
    iApply expose_stack. by iApply (dispatch_service with "Hget Hfree Hcall").
  Qed.

  Variable lookup : binding Σ (Id * Id) (api_result (Id * bool) E).
  Variable drop : binding Σ (method_target Id) unit.

  (* Re-establish liveness in each intermediate world from the graph.
     Neither lookup nor the allocator must preserve the entire heap. *)
  Theorem method_entry arity :
    item_call_spec runtime hold hold (found_ref hold) (lookup_method v) lookup -∗
    acquire_spec mem runtime area buf -∗ free_spec mem runtime area buf -∗
    flat_vector_spec v runtime hold None FunctionEntry call -∗
    target_drop_spec (methods v) runtime (λ t, hold (method_function t)) drop -∗
    api MethodEntry arity (stack_entry γ MethodEntry (method_call buf call lookup drop)).
  Proof.
    iIntros "Hlookup Hget Hfree Hcall Hdrop".
    iPoseProof (dispatch_service with "Hget Hfree Hcall") as "Hdispatch".
    iApply expose_stack.
    iApply (implement_method with "Hlookup Hdispatch Hdrop []"). iApply positional_reentry.
  Qed.
End Combined.
