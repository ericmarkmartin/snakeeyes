From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Protocol.
From SnakeEyes.Examples.Protocol Require Import Proof.
From SnakeEyes.CPython Require Import ProtocolCode Probe Callable TableChecks
  IteratorChecks SequenceCheck TypeChecks NumberCheck.

Local Open Scope string_scope.

(* A symbol map for the generated functions. Only the addresses used
   by the selected check occur in its obligations. *)
Record check_symbols := {
  type_fn : loc;
  has_feature_fn : loc;
  index_fn : loc;
  is_type_fn : loc;
  type_check_fn : loc;
  subtype_fn : loc;
  complex_type : loc;
  next_stub : addr;
}.

Definition check_body env op : function :=
  match op with
  | CheckCallable => TruthCode.impl_PyCallable_Check (type_fn env)
  | CheckSequence => impl_PySequence_Check (has_feature_fn env) (type_fn env)
  | CheckMapping => impl_PyMapping_Check (type_fn env)
  | CheckNumber => impl_PyNumber_Check (complex_type env) (type_check_fn env) (type_fn env)
  | CheckIndex => impl_PyIndex_Check (index_fn env)
  | CheckIterator => impl_PyIter_Check (type_fn env) (fn_loc (next_stub env))
  | CheckAsyncIterator => impl_PyAIter_Check (type_fn env) (fn_loc (next_stub env))
  | CheckBuffer => impl_PyObject_CheckBuffer (type_fn env)
  end.

Section Implementations.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable capabilities : W -> O -> capability -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition check_heap env op : iProp Σ :=
    let access := check_access capabilities runtime receiver in
    match op with
    | CheckCallable => call_fields capabilities runtime receiver
    | CheckSequence => access (λ p has, sequence_view p (has DictFamily) (has SequenceItem))
    | CheckMapping => access (λ p has,
        table_view p "tp_as_mapping" struct_mapping "mp_subscript" (has MappingSubscript))
    | CheckNumber => access (λ p has, number_view p (complex_type env) (subtype_fn env) has)
    | CheckIndex => access (λ p has, table_view p "tp_as_number" struct_number "nb_index" (has IndexSlot))
    | CheckIterator => access (λ p has, iterator_view p (next_stub env) (has NextSlot))
    | CheckAsyncIterator => access (λ p has, async_iterator_view p (next_stub env) (has AsyncNextSlot))
    | CheckBuffer => access (λ p has,
        table_view p "tp_as_buffer" struct_buffer "bf_getbuffer" (has GetBufferSlot))
    end.

  Definition check_helpers env op : iProp Σ :=
    (fntbl_entry (type_fn env) impl_Py_TYPE ∗
      match op with
      | CheckSequence => fntbl_entry (has_feature_fn env) impl_PyType_HasFeature
      | CheckNumber =>
          fntbl_entry (is_type_fn env) (impl_Py_IS_TYPE (type_fn env)) ∗
          fntbl_entry (type_check_fn env)
            (impl_PyObject_TypeCheck (subtype_fn env) (is_type_fn env) (type_fn env))
      | CheckIndex => fntbl_entry (index_fn env) (impl__PyIndex_Check (type_fn env))
      | _ => True
      end)%I.

  Lemma wp_protocol_export env op api :
    check_heap env op -∗ check_helpers env op -∗
    fntbl_entry api (check_body env op) -∗ check_spec capabilities runtime receiver op api.
  Proof.
    destruct op; iIntros "Hheap [#Htype #Hhelpers] #Hfn".
    { by iApply (wp_PyCallable_Check with "Hheap Htype Hfn"). }
    all: iApply (implement_check with "Hheap"); iIntros "!>" (p has).
    - by iApply (read_PySequence_Check with "Htype Hhelpers Hfn").
    - by iApply (read_PyMapping_Check with "Htype Hfn").
    - iDestruct "Hhelpers" as "[#His #Hcheck]".
      by iApply (read_PyNumber_Check with "Htype His Hcheck Hfn").
    - by iApply (read_PyIndex_Check with "Htype Hhelpers Hfn").
    - by iApply (read_PyIter_Check with "Htype Hfn").
    - by iApply (read_PyAIter_Check with "Htype Hfn").
    - by iApply (read_PyObject_CheckBuffer with "Htype Hfn").
  Qed.

  Corollary wp_linked_protocol env op api client :
    check_heap env op -∗ check_helpers env op -∗ fntbl_entry api (check_body env op) -∗
    fntbl_entry client (check_client op api) -∗ check_spec capabilities runtime receiver op client.
  Proof.
    iIntros "Hheap Hhelpers Hfn #Hclient".
    iPoseProof (wp_protocol_export with "Hheap Hhelpers Hfn") as "#Hapi".
    iIntros "!>" (p o w err) "Hp Hw".
    iApply (wp_protocol_client with "Hclient Hapi Hp Hw").
  Qed.
End Implementations.
