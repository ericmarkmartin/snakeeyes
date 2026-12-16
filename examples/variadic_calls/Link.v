From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Calls Methods VectorArguments
  VectorCall StackCall ArgumentStack.
From SnakeEyes.Iris Require Import Contract Loan Ownership Publication Methods ItemCalls
  VectorArguments MethodLookup VectorDispatch StackReserve ArgumentStack.
From SnakeEyes.CAPI Require Import Binary Binding Reference BuildValue ArgumentLink.
From SnakeEyes.Examples.VariadicCalls Require Import Code Proof.

Section Linked.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable rest : W -> option E -> iProp Σ.
  Variable receive owned : loc -> Id -> iProp Σ.
  Variable read : binding Σ loc Id.
  Variable publish : binding Σ (api_result Id E) val.
  Variable area : nat -> iProp Σ.
  Variable buf : buffers Σ E.
  Variable call : binding Σ (Id * vector_args Id) (api_result Id E).
  Variable lookup : binding Σ (Id * Id) (api_result (Id * bool) E).
  Variable drop : binding Σ (method_target Id) unit.
  Local Notation runtime := (vector_runtime γ (heap_of v) rest).
  Local Notation hold := (root γ).
  Local Notation ref := (live receive).

  (* The C proof uses the logical services and the body refinement
     directly. In particular no ObjArgs API contract is a premise. *)
  Theorem wp_forwarded client api p n x name w answer last :
    is_text (calls v) w name ->
    effect_at (invoke_stack v mem MethodEntry [x;name;x;x;x;x;x]) w answer last ->
    fntbl_entry client (impl_client_method_five api) -∗
    loan_spec runtime ref hold read -∗
    item_call_spec runtime hold hold (found_ref hold) (lookup_method v) lookup -∗
    acquire_spec mem runtime area buf -∗ free_spec mem runtime area buf -∗
    flat_vector_spec v runtime hold None FunctionEntry call -∗
    target_drop_spec (methods v) runtime (λ t, hold (method_function t)) drop -∗
    publication_spec runtime hold pointer_value owned publish -∗
    links read publish MethodEntry (method_call buf call lookup drop) 7 api -∗
    ref p x -∗ ref n name -∗ runtime w None -∗
    WP call_pair client p n {{ out,
      ref p x ∗ ref n name ∗ new_ref_result runtime owned answer last out }}.
  Proof.
    iIntros (Hname Htrace) "Hfn Hread Hlookup Hget Hfree Hcall Hdrop Hpub Hbody Hp Hn Hw".
    iPoseProof (method_api γ v mem rest receive owned read publish area buf call lookup drop 7 api
      with "Hread Hlookup Hget Hfree Hcall Hdrop Hpub Hbody") as "Hapi".
    iPoseProof (wp_method_five v mem runtime receive owned client api p n x name w Hname
      with "Hfn Hapi Hp Hn Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (Htrace out after) Hstep) as [-> ->]. done.
  Qed.
End Linked.
