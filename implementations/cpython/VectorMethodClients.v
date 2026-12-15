From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Methods Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Binary Reference VectorCall.
From SnakeEyes.CPython Require Import MethodDispatch CheckCallFrame VectorFields
  VectorClients VectorComparison VectorMethodFrame VectorMethodLookup VectorMethod
  VectorMethodStable.
From SnakeEyes.Examples.VectorCall Require Import Code Proof.

Section Clients.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable dec get t tls : loc.
  Variable resolve : W -> Id -> option addr.
  Variable checker : check_symbols.
  Variable class : W -> E -> loc.
  Local Notation api := (vector_api m runtime receiver owned address MethodEntry).
  Local Notation target_root := (λ fn target, receiver fn (method_function target)).

  Definition vector_method_implementation : iProp Σ :=
    (vector_implementation m runtime receiver owned address env t tls resolve checker class ∗
      vector_locations m runtime receiver address ∗
      vm_get_method m runtime receiver target_root address get ∗
      drop_target_spec (methods m) runtime target_root dec)%I.

  Lemma wp_vector_method_api fn :
    vm_names_stable m ->
    fntbl_entry fn (vector_method_body env dec get) -∗ vector_method_implementation -∗ api fn.
  Proof.
    iIntros (Hstable) "Hfn (Hlib & Hloc & Hfind & Hdrop)".
    iDestruct (wp_vector_implementation with "Hlib") as "[Hget Hcall]".
    iPoseProof (vm_stable_arguments _ _ _ _ Hstable with "Hloc") as "Hstable".
    iApply (wp_PyObject_VectorcallMethod with "Hfn Hget Hfind Hstable [] Hcall Hdrop").
    iIntros "!>" (fn' target) "$". by iIntros "$".
  Qed.

  Theorem wp_method_vector_client client fn :
    vm_names_stable m ->
    fntbl_entry client (impl_client_method fn) -∗
    fntbl_entry fn (vector_method_body env dec get) -∗
    vector_method_implementation -∗ api client.
  Proof.
    iIntros (Hstable) "Hclient Hfn Hlib".
    iPoseProof (wp_vector_method_api fn Hstable with "Hfn Hlib") as "Hapi".
    by iApply (wp_vector _ _ _ _ _ MethodEntry client fn with "Hclient Hapi").
  Qed.

  Theorem wp_method_zero_client client fn p name x w :
    vm_names_stable m -> is_text (calls m) w name ->
    fntbl_entry client (impl_client_method_zero fn) -∗
    fntbl_entry fn (vector_method_body env dec get) -∗
    vector_method_implementation -∗ receiver p name -∗
    live_argument receiver (address x) (Some x) -∗ runtime w None -∗
    WP call_pair client p (address x) {{ r, receiver p name ∗
      live_argument receiver (address x) (Some x) ∗
      object_post runtime owned (method m name x (VectorArgs [] []) w) r }}.
  Proof.
    iIntros (Hstable Hname) "Hclient Hfn Hlib Hp Hx Hw".
    iAssert (⌜live (heap_of m w) x⌝)%I as %Hlive.
    { iDestruct "Hlib" as "(_ & #Hloc & _)". iDestruct "Hx" as "[_ Hx]".
      by iDestruct ("Hloc" with "Hx Hw") as %(_ & _ & Hx). }
    iPoseProof (wp_vector_method_api fn Hstable with "Hfn Hlib") as "Hapi".
    by iApply (wp_method_zero _ _ _ _ _ _ _ _ _ _ _ Hname Hlive with "Hclient Hapi Hp Hx Hw").
  Qed.
End Clients.
