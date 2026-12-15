From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MethodDef CFunctions.
From SnakeEyes.CAPI Require Import Unary Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import CFunctionCode CFunctionCheck CFunctionFields.

Definition getter_inline k :=
  match k with
  | GetCode => impl_PyCFunction_GET_FUNCTION
  | GetSelf => impl_PyCFunction_GET_SELF
  | GetFlags => impl_PyCFunction_GET_FLAGS
  end.

Section View.
  Context `{!refinedcG Σ} {W O Fn : Type}.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.

  Definition stored_location w (b : builtin O Fn) :=
    default NULL_loc (pointer_of w <$> stored_self b).

  Definition builtin_fields h w b : iProp Σ :=
    (∃ ml, method_pointer h ml ∗ method_entry N address code ml (definition b) ∗
       visible_self h (definition b) (stored_location w b) ∗
       ⌜∀ s, exposed_self b = Some s -> live w s ∧ (pointer_of w s).2 ≠ 0⌝)%I.

  Definition getter_value k w (b : builtin O Fn) (v : val) :=
    match k with
    | GetCode => v = val_of_loc (address (callback_code b)) ∧ (address (callback_code b)).2 ≠ 0
    | GetSelf => borrowed live pointer_of w (exposed_self b) v
    | GetFlags => val_to_Z v i32 = Some (flags b)
    end.

  Lemma wp_builtin_helper k helper h w b :
    fntbl_entry helper (getter_inline k) -∗ builtin_fields h w b -∗
    WP call_ptr helper h {{ v, ⌜getter_value k w b v⌝ ∗ builtin_fields h w b }}.
  Proof.
    iIntros "Hhelper Hfields". iDestruct "Hfields" as (ml) "(Hml & #Hentry & Hself & %Hlive)".
    destruct k.
    - iPoseProof (wp_PyCFunction_GET_FUNCTION with "Hhelper Hml Hentry") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hml]".
      iSplit; first done. iExists ml. by iFrame "Hentry ∗".
    - iPoseProof (wp_PyCFunction_GET_SELF with "Hhelper Hml Hentry Hself") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hml & Hself)".
      iSplit; last by iExists ml; iFrame "Hentry ∗".
      iPureIntro. rewrite /getter_value /stored_location /exposed_self.
      rewrite /exposed_self in Hlive.
      destruct (static_method (method_flags (definition b))); first apply val_to_of_loc.
      destruct (stored_self b) as [s|]; last apply val_to_of_loc.
      destruct (Hlive s eq_refl) as [Hs Hnz]. by split; [|split; [apply val_to_of_loc|]].
    - iPoseProof (wp_PyCFunction_GET_FLAGS with "Hhelper Hml Hentry") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hml]".
      iSplit; first done. iExists ml. by iFrame "Hentry ∗".
  Qed.

  Definition inspected env h w (obj : option (builtin O Fn)) : iProp Σ :=
    match obj with
    | Some b => (getter_type_view env h true ∗ builtin_fields h w b)%I
    | None => getter_type_view env h false
    end.

  (* Once the object is known, the error helper is unreachable. *)
  Lemma wp_known_builtin k api env helper h w b :
    fntbl_entry api (getter_body k env helper) -∗ check_code env -∗
    fntbl_entry helper (getter_inline k) -∗ inspected env h w (Some b) -∗
    WP call_ptr api h {{ v, ⌜getter_value k w b v⌝ ∗ inspected env h w (Some b) }}.
  Proof.
    iIntros "Hapi Hcheck Hhelper [Htype Hfields]".
    iApply (wp_checked_getter with "Hapi Hcheck Htype"). iIntros "Htype".
    iPoseProof (wp_builtin_helper with "Hhelper Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hfields]". by iFrame.
  Qed.

  Context {E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition inspect_access env : iProp Σ :=
    (□ ∀ h f w, reference receiver h f -∗ runtime w None -∗
      inspected env h w (inspect m w f) ∗
      (inspected env h w (inspect m w f) -∗ reference receiver h f ∗ runtime w None))%I.
End View.
