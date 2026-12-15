From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Modules.
From SnakeEyes.Iris Require Import Contract Modules.
From SnakeEyes.CAPI Require Import Unary Binary Ternary CString Reference Status Binding ObjectCall.

Section Modules.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : module_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition new_module_spec api :=
    new_spec model runtime cstring (object_binding owned_ref (call_ptr api)).

  Definition new_named_spec api :=
    named_spec model runtime receiver (object_binding owned_ref (call_ptr api)).

  Definition field_object_spec f api :=
    metadata_spec model runtime receiver f (object_binding owned_ref (call_ptr api)).

  Definition field_bytes_spec f api :=
    metadata_bytes_spec model runtime receiver
      (λ w, terminated_loan (runtime w None) (λ _, True))
      (λ v, val_to_loc v = Some NULL_loc) f (projected_binding (call_ptr api) id).

  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition module_dict_spec api :=
    dictionary_spec model runtime receiver (λ w d, borrowed live address w (Some d))
      (projected_binding (call_ptr api) id).

  Definition private_ptr_spec which api :=
    pointer_spec model runtime receiver which (caesium_binding (call_ptr api) pointer_value).

  Definition set_doc_spec api :=
    doc_spec model runtime receiver cstring
      (int_binding status_code (λ a, call_pair api a.1 a.2)).

  Definition add_type_spec api :=
    type_spec model runtime receiver (int_binding status_code (λ a, call_pair api a.1 a.2)).

  Definition add_int_spec (api : loc) :=
    int_spec model runtime receiver cstring (λ v n, ⌜val_to_Z v i64 = Some n⌝)%I
      (int_binding status_code (λ a, Call (Val api) [Val (a.1.1 : loc); Val (a.1.2 : loc); Val a.2])).

  Definition add_string_spec api :=
    string_spec model runtime receiver cstring
      (int_binding status_code (λ a, call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Definition value_arg (p : loc) value := optional_ref owned_ref value (val_of_loc p).

  Definition module_add_spec mode api :=
    add_spec model runtime receiver cstring (live_argument receiver) value_arg mode
      (int_binding status_code (λ a, call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Lemma wp_new_name api p x name w s :
    initialized model w x name -> string_view (strings (codec_ops model)) w name s ->
    field_object_spec ModuleName api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ optional_ref owned_ref (Some name) v ∗ runtime w None }}.
  Proof.
    iIntros (Hinit Hname) "Hapi Hp Hw".
    iPoseProof (run_new_name _ _ _ _ _ _ _ _ _ Hinit Hname with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & $ & $)". done.
  Qed.
End Modules.
