From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields.
From SnakeEyes.Iris Require Import Contract Effects.
Require SnakeEyes.Iris.ExceptionFields.
From SnakeEyes.CAPI Require Import Unary Binary Reference Status CString Binding.

Section Fields.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  (* A const char * loan includes the terminator. Return the fraction to
     recover the runtime before a call that could invalidate the pointer. *)
  Definition borrowed_name w err cls v : iProp Σ :=
    terminated_loan (runtime w err) (λ bytes, byte0 ∉ bytes) (type_name model w cls) v.

  Definition getter_entry api : binding Σ loc val :=
    projected_binding (call_ptr api) id.

  Definition name_spec api :=
    Iris.ExceptionFields.name_spec model runtime receiver
      (λ restore data v, terminated_loan restore (λ bytes, byte0 ∉ bytes) data v)
      (getter_entry api).

  (* Missing optional fields return NULL without setting an exception.
     An actual Python None in the field still supplies a strong reference. *)
  Definition getter_spec f api :=
    Iris.ExceptionFields.getter_spec model runtime receiver (optional_ref owned_ref) f
      (getter_entry api).

  Definition pair_call api (a : loc * loc) := call_pair api a.1 a.2.

  Definition set_args_spec api :=
    Iris.ExceptionFields.set_args_spec model runtime receiver (live_argument receiver)
      (projected_binding (pair_call api) (λ _, tt)).

  (* Accept the raw pointer returned by a getter, including either NULL
     representation. The setter consumes the reference on a non-null input. *)
  Definition link_entry (api : loc) : binding Σ (loc * val) unit :=
    projected_binding (λ a : loc * val, Call (Val api) [Val a.1; Val a.2]) (λ _, tt).

  Definition set_link_spec which api :=
    Iris.ExceptionFields.set_link_spec model runtime receiver (optional_ref owned_ref) which
      (link_entry api).

  Definition set_trace_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x e value w, ⌜instance_of (view model) w x = Some e⌝ -∗
      receiver p x -∗ live_argument receiver q value -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ live_argument receiver q value ∗
        ∃ out after, ⌜set_trace model e w value out after⌝ ∗ int_result runtime status_code out after v }})%I.

  Theorem set_trace_spec_equiv api :
    set_trace_spec api ⊣⊢
    Iris.ExceptionFields.set_trace_spec model runtime receiver (live_argument receiver)
      (int_binding status_code (pair_call api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q x e value w Hx) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p q x e value w with "[//] Hp Hq Hw") as "H";
      iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "(Hp & Hq & H)". iDestruct "H" as (out after Hstep) "H".
      iEval (rewrite int_result_equiv) in "H". iDestruct "H" as "[Hv Hw]".
      iExists out. iFrame "Hv". iExists after. by iFrame.
    - iDestruct "H" as (out Hv after Hstep) "[[$ $] Hw]".
      iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.

  Lemma wp_transfer_calls from to get put p x e w err :
    instance_of (view model) w x = Some e ->
    getter_spec (Link from) get -∗ set_link_spec to put -∗
    receiver p x -∗ runtime w err -∗ WP call_ptr get p
      {{ v, WP Call (Val put) [Val p; Val v] {{ _, receiver p x ∗
        ∃ after, ⌜replace model (Link to) e (linked model from w e) w err after⌝ ∗
          runtime after err }} }}.
  Proof.
    apply (Iris.ExceptionFields.run_transfer model runtime receiver (optional_ref owned_ref)
      from to (getter_entry get) (link_entry put) p x e w err).
  Qed.
End Fields.
