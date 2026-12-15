From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Capsules.
From SnakeEyes.Iris Require Import Contract Capsules.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Indexed CString Reference Status Binding ObjectCall.

Definition raw_arg (p : loc) := pointer_value (val_of_loc p).
Definition address_result {E} v (out : api_result (option loc) E) :=
  pointer_value v (encode_result id None out).1.

Section Capsules.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : capsule_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  (* Retain a fraction for each stored name. The binding may additionally
     require resources for the foreign payload and the destructor. *)
  Variable foreign : capsule loc -> iProp Σ.

  Definition name_storage (name : option (loc * text)) : iProp Σ :=
    match name with
    | None => emp%I
    | Some (p,data) => (∃ q, cstring_fraction p q data)%I
    end.

  Definition capsule_storage c : iProp Σ :=
    (name_storage (label c) ∗ foreign c)%I.

  Definition capsule_new_spec api :=
    create_spec model runtime raw_arg capsule_storage
      (object_binding owned_ref (λ a, call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Definition named_call api (a : loc * (loc * Qp)) := call_pair api a.1 a.2.1.

  Definition is_valid_spec api :=
    valid_spec model runtime (live_argument receiver) optional_cstring_fraction
      (caesium_binding (named_call api) (λ v ok, val_to_Z v i32 = Some (bool_code ok))).

  Definition get_pointer_spec api :=
    pointer_spec model runtime (live_argument receiver) optional_cstring_fraction
      (caesium_binding (named_call api) address_result).

  Definition getter_spec which api :=
    field_spec model runtime (live_argument receiver) which
      (caesium_binding (call_ptr api) address_result).

  Definition setter_spec which api :=
    edit_spec model runtime (live_argument receiver) raw_arg capsule_storage which
      (int_binding status_code (λ a, call_pair api a.1 a.2)).

  Lemma exchange_name w obj c name R :
    view model w obj = Some c ->
    name_storage name -∗
    (foreign c ==∗ foreign (Capsule (pointer c) name (destructor c) (context c)) ∗ R) -∗
    exchange model capsule_storage w obj (SetName name) (name_storage (label c) ∗ R).
  Proof.
    intros Hc. rewrite /exchange Hc /=. iIntros "Hnew Hforeign [Hold Hc]".
    iMod ("Hforeign" with "Hc") as "[Hf HR]". iModIntro. by iFrame.
  Qed.

  (* A successful validity test and this call share exactly the same
     world and expected name. The address is non-null in that case. *)
  Lemma wp_valid_pointer api p q frac obj name w :
    valid model w obj name = true ->
    get_pointer_spec api -∗ live_argument receiver p obj -∗
    optional_cstring_fraction (q,frac) name -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜pointer_value v (find model w obj name)⌝ ∗
      live_argument receiver p obj ∗ optional_cstring_fraction (q,frac) name ∗ runtime w None }}.
  Proof.
    iIntros (Hv) "Hapi Hp Hq Hw".
    iPoseProof (run_valid_pointer model runtime (live_argument receiver) optional_cstring_fraction
      _ p (q,frac) obj name w Hv with "Hapi Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hcode) "(-> & ($ & $) & $)". done.
  Qed.

  Variable imports : import_model W O loc E.

  (* The legacy no_block argument has no effect. *)
  Definition capsule_import_spec (api : loc) : iProp Σ :=
    (□ ∀ index flag, ⌜val_to_Z index i32 = Some flag⌝ -∗
      import_spec imports runtime cstring
        (caesium_binding (λ p, call_index api p index) address_result))%I.
End Capsules.
