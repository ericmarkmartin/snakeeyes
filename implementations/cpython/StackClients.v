From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup HookOverride
  Calls Interop CallViews CallStack VectorCall.
From SnakeEyes.Palladium Require Import ExpressionEffects ExpressionHookOwnership
  ExpressionHookSafety StackRuns StackCallbacks StackCallbackGraph StackCallbackSafety.
From SnakeEyes.CAPI Require Import Unary Reference Calls CFunctions.
From SnakeEyes.CPython Require Import ReferenceCode Retain CheckCallFrame VectorFields
  VectorBridge VectorClients VectorNoArgs.
From SnakeEyes.Examples.CFunctions Require Import Code Stack.

Local Open Scope nat_scope.

(* Link both generated clients to the corresponding CPython entry
   bodies. The runtime still supplies a representation of ownership,
   callable slot implementations, and physical tables. *)
Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : hook_world -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable model : lookup_model hook_world nat unit.
  Variable expected : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hlookup : reader_update (Σ:=field_resources) model expected final.
  Local Notation m := (callback_semantics model).
  Local Notation ref := (reference owned).
  Local Notation null := (val_of_loc NULL_loc).
  Local Notation result := (name_exception (λ _ : unit, 7) expected).
  Local Notation trace xs :=
    (stack_terminates (callback_program model) (Dispatching 13 xs []) (hook_start,None)).

  Theorem wp_cpython_stack_echo client retain xinc inc p x :
    live (field_heap hook_start) x ->
    fntbl_entry client (impl_client_echo retain) -∗
    fntbl_entry retain (ReferenceCode.impl_Py_IncRef xinc) -∗
    fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) -∗
    fntbl_entry inc ReferenceCode.impl_Py_INCREF -∗
    argument_counts runtime owned owned -∗
    ref p x -∗ runtime hook_start None -∗
    ⌜callback_safe model 13 [15;x]⌝ ∗
    WP callback_call client (null,p) {{ v, ref p x ∗ object_post runtime owned
      (λ r after, trace [15;x] r after ∧ r = Returned x ∧ after = hook_start)%type v }}.
  Proof.
    iIntros (Hx) "Hfn Hretain Hxinc Hinc Hcounts Hx Hw".
    iPoseProof (wp_Py_IncRef runtime owned owned _ _ _ with "Hretain Hxinc Hinc Hcounts")
      as "Hapi".
    by iApply (wp_stack_echo runtime owned model expected final Hlookup _ _ _ _ Hx
      with "Hfn Hapi Hx Hw").
  Qed.

  Context {Key S : Type}.
  Variable base : vector_model hook_world nat Key S nat.
  Variable address : nat -> loc.
  Variable env : vector_symbols.
  Variable t tls : loc.
  Variable target : hook_world -> nat -> option addr.
  Variable checker : check_symbols.
  Variable class : hook_world -> nat -> loc.
  Local Notation vector := (positional_vectors m base).

  (* The empty vector and the absent tuple are two ways to enter
     the same callback. No additional pure agreement axiom is needed. *)
  Theorem wp_cpython_stack_relay client api p :
    fntbl_entry client (impl_client_relay api) -∗
    fntbl_entry api (noargs_body env) -∗
    vector_implementation vector runtime ref owned address env t tls target checker class -∗
    ref p 11 -∗ runtime hook_start None -∗
    ⌜callback_safe model 13 [10;11]⌝ ∗
    WP callback_call client (null,p) {{ v, ref p 11 ∗ object_post runtime owned
      (λ r after, trace [10;11] r after ∧ r = result ∧ after = final)%type v }}.
  Proof.
    iIntros "Hfn Hapi Hlib Hx Hw".
    iDestruct (wp_vector_implementation with "Hlib") as "[Hget Hdispatch]".
    have Hagree : noargs_agreement vector by intros f w out after Hr.
    iPoseProof (wp_PyObject_CallNoArgs _ _ _ _ _ _ _ api Hagree
      with "Hapi Hget Hdispatch") as "Hcall".
    iApply (wp_stack_relay runtime owned model expected final Hlookup (calls vector)
      client api p with "Hfn [Hcall] Hx Hw").
    - intros r after. by apply noargs_sound.
    - by iNext.
  Qed.
End Clients.
