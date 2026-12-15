From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Methods VectorArguments
  VectorCall VectorForward.
From SnakeEyes.Iris Require Import Contract Ownership Methods ItemCalls OperatorPhase Loan
  Publication GraphRead VectorArguments VectorCall MethodLookup VectorForward VectorDispatch
  VectorNames VectorKeys VectorExport.
From SnakeEyes.CAPI Require Import Reference Binding VectorCount VectorCall VectorLoan.

(* A possible implementation of the entry protocol. Count extraction
   and array loads use Caesium. Tuple observation and temporary keyword
   roots are logical operations on the object graph. Identifying this
   composition with a particular runtime's code is a separate proof. *)
Section Assembly.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable m : vector_model W Id Key Slot E.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable count : loc.
  Variable resolve : binding Σ loc Id.
  Variable optional : binding Σ loc (option Id).
  Variable publish : binding Σ (api_result Id E) val.
  Local Notation hold := (root γ).
  Local Notation runtime := (vector_runtime γ (heap_of m) rest).
  Local Notation params := (arguments receiver address).
  Local Notation unpack := (unpack_frame (count_entry count) resolve optional
    (read_names (graph_read γ read_tuple))).
  Local Notation entry := (binding Σ (Id * vector_args Id) (api_result Id E)).
  Local Notation handles := (loan_spec runtime receiver hold resolve).
  Local Notation nullable := (loan_spec runtime (live_argument receiver) (accepted_ref hold) optional).
  Local Notation output := (publication_spec runtime hold pointer_value owned publish).

  Definition assembled_vector (call : option Id -> entry) :=
    vector_export resolve unpack pointer_value owned publish
      (λ names, with_keys change_roots change_roots (call names)).

  Theorem assemble_vector kind call :
    nargs_api count -∗ handles -∗ nullable -∗
    (□ ∀ names, flat_vector_spec m runtime hold names kind (call names)) -∗ output -∗
    vector_spec m runtime receiver params kind (assembled_vector call).
  Proof.
    rewrite nargs_api_equiv.
    iIntros "#Hcount #Hresolve #Hoptional #Hcall #Hpublish".
    iApply (export_flat m runtime hold receiver params kind resolve unpack pointer_value owned
      publish change_roots change_roots call with "Hresolve [] [] [] Hcall Hpublish").
    - iApply (implement_frame m runtime hold receiver address (count_entry count) resolve optional
        (read_names (graph_read γ read_tuple)) kind with "Hcount Hresolve Hoptional []").
      iApply logical_names_reader.
    - iApply acquire_name_roots.
    - iApply release_name_roots.
  Qed.

  Theorem assemble_named lookup call drop :
    (∀ names, lookup_preserves_names m names) ->
    nargs_api count -∗ handles -∗ nullable -∗
    item_call_spec runtime hold hold (found_ref hold) (lookup_method m) lookup -∗
    (□ ∀ names, flat_vector_spec m runtime hold names FunctionEntry (call names)) -∗
    target_drop_spec (methods m) runtime (λ t, hold (method_function t)) drop -∗ output -∗
    vector_spec m runtime receiver params MethodEntry
      (assembled_vector (λ names, named_binding lookup (call names) drop)).
  Proof.
    iIntros (Hstable) "#Hcount #Hresolve #Hoptional #Hlookup #Hcall #Hdrop #Hpublish".
    iApply (assemble_vector with "Hcount Hresolve Hoptional [] Hpublish").
    iIntros "!>" (names).
    iApply (implement_named_entry m runtime hold names lookup (call names) drop
      with "Hlookup (Hcall) Hdrop []").
    iApply (graph_reentry γ m rest names (Hstable names)).
  Qed.
End Assembly.
