From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.Iris Require Import Contract BuildConverter.
From SnakeEyes.CAPI Require Import Unary Binding CString BuildInput.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

(* On this version of CPython all three spellings take the converter
   path before the ordinary N transfer case. *)
Inductive tag := OCode | SCode | NCode.
Definition spelling t : text :=
  [match t with OCode => 79 | SCode => 83 | NCode => 78 end; 38].
Definition args (k d : loc) := [VaList.Ptr VaList.Builder k; VaList.Ptr VaList.VoidPtr d].
Definition direct_call (api : loc) (a : format_arg * (loc * loc)) :=
  build_call api (a.1,[val_of_loc a.2.1;val_of_loc a.2.2]).

Section Converter.
  Context `{!refinedcG Σ}.
  Definition fmt t (f : format_arg) := cstring_fraction f.1 f.2 (spelling t).
  Definition pair (p : loc * loc) k d : iProp Σ := ⌜p = (k,d)⌝%I.
  Definition callback (k : loc) : binding Σ loc val := projected_binding (call_ptr k) id.
  Definition direct t api :=
    spec (fmt t) pair callback (projected_binding (direct_call api) id).

  Theorem wp_convert t api f k d (Φ : val -> iProp Σ) :
    direct t api -∗ fmt t f -∗ WP call_ptr k d {{ Φ }} -∗
    WP direct_call api (f,(k,d)) {{ r, fmt t f ∗ Φ r }}.
  Proof.
    iIntros "#Hapi Hf Hcb".
    iPoseProof ("Hapi" $! f (k,d) k d Φ with "Hf [] Hcb") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (r) "[$ [_ $]]".
  Qed.

  Variable project : VaList.projection Σ.
  Definition cursor (p k d : loc) := VaList.active project p (args k d).
  Definition via_copy t api :=
    spec (fmt t) cursor callback (projected_binding (cursor_call api) id).

  Theorem wp_va_convert t api f p k d (Φ : val -> iProp Σ) :
    via_copy t api -∗ fmt t f -∗ cursor p k d -∗ WP call_ptr k d {{ Φ }} -∗
    WP cursor_call api (f,p) {{ r, fmt t f ∗ cursor p k d ∗ Φ r }}.
  Proof.
    iIntros "#Hapi Hf Hp Hcb". iApply ("Hapi" $! f p k d Φ with "Hf Hp Hcb").
  Qed.
End Converter.
