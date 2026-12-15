From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BuildValue BuildFormat.
From SnakeEyes.Iris Require Import BuildValue.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward ObjectCall Reference CString BuildValue BuildFormat.
From SnakeEyes.Examples.BuildValue Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : build_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation spec := (build_api m runtime receiver owned).

  Inductive shape := Empty | Single | Pair.
  Definition arity a := match a with Empty => 0%nat | Single => 1%nat | Pair => 2%nat end.
  Definition wrapper a := match a with
    | Empty => impl_client_empty | Single => impl_client_one | Pair => impl_client_two end.

  Lemma wp_arguments a client api p vs (Φ : val -> iProp Σ) :
    length vs = arity a -> fntbl_entry client (wrapper a api) -∗
    WP build_call api (p,vs) {{ Φ }} -∗ WP build_call client (p,vs) {{ Φ }}.
  Proof.
    destruct a,vs as [|h [|k [|l tail]]]; intros Hlen; try done.
    - apply wp_forward_ptr.
    - apply wp_forward_pair.
    - refine (wp_forward_three client api PtrOp p.1 (val_of_loc h) k Φ _ _).
      + apply val_of_loc_n_length.
      + apply mem_cast_id_loc.
  Qed.

  Local Notation with_format := (build_spec m runtime (live receiver) (live owned)).

  Lemma wp_direct lang a client api :
    fntbl_entry client (wrapper a api) -∗
    with_format lang (direct (arity a)) (object_binding owned (build_call api)) -∗
    with_format lang (direct (arity a)) (object_binding owned (build_call client)).
  Proof.
    iIntros "#Hfn #Hapi !>" (p vs how args loans w Hcover) "Hf %Hv Hloans Hmove Hw".
    iApply (wp_arguments a client api p vs _ (proj2 Hv) with "Hfn").
    iApply ("Hapi" with "[//] Hf [] Hloans Hmove Hw"). done.
  Qed.

  Theorem wp_spelled a client api :
    fntbl_entry client (wrapper a api) -∗
    objects m runtime receiver owned (arity a) api -∗
    objects m runtime receiver owned (arity a) client.
  Proof.
    iIntros "#Hfn Hapi" (s). iApply (wp_direct (spelled s) a with "Hfn").
    by iApply ("Hapi" $! s).
  Qed.

  Lemma wp_empty client api :
    fntbl_entry client (impl_client_empty api) -∗
    spec 0 api -∗ spec 0 client.
  Proof. exact (wp_direct format Empty client api). Qed.

  Lemma wp_one client api :
    fntbl_entry client (impl_client_one api) -∗
    spec 1 api -∗ spec 1 client.
  Proof. exact (wp_direct format Single client api). Qed.

  Lemma wp_two client api :
    fntbl_entry client (impl_client_two api) -∗
    spec 2 api -∗ spec 2 client.
  Proof. exact (wp_direct format Pair client api). Qed.

  Lemma wp_one_null_for lang client api :
    fntbl_entry client (impl_client_one api) -∗
    null_spec m runtime lang (direct 1) NULL_loc (object_binding owned (build_call api)) -∗ null_spec m runtime lang (direct 1) NULL_loc (object_binding owned (build_call client)).
  Proof.
    iIntros "#Hfn #Hapi !>" (p vs mode w saved) "Hf %Hv Hw".
    destruct Hv as [-> _]. iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "Hf [] Hw"). done.
  Qed.

  Lemma wp_one_null client api :
    fntbl_entry client (impl_client_one api) -∗
    null_api m runtime owned api -∗ null_api m runtime owned client.
  Proof. exact (wp_one_null_for format client api). Qed.

  Lemma wp_one_null_spelled client api :
    fntbl_entry client (impl_client_one api) -∗
    null_object m runtime owned api -∗ null_object m runtime owned client.
  Proof.
    iIntros "#Hfn Hapi" (s). iApply (wp_one_null_for (spelled s) with "Hfn").
    by iApply ("Hapi" $! s).
  Qed.

  Theorem wp_lend client api p q x w s :
    accepts Automatic [Retain] s ->
    fntbl_entry client (impl_client_one api) -∗
    objects m runtime receiver owned 1 api -∗
    cstring_fraction p.1 p.2 s -∗ live receiver q x -∗ runtime w None -∗
    WP call_pair client p.1 q {{ v, optional_ref owned (Some x) v ∗
      cstring_fraction p.1 p.2 s ∗ live receiver q x ∗ runtime w None }}.
  Proof.
    iIntros (Hs) "Hfn Hapi Hf Hx Hw".
    iPoseProof (wp_spelled Single with "Hfn Hapi") as "H".
    iSpecialize ("H" $! s).
    iPoseProof (run_retain m runtime (live receiver) (live owned) (spelled s) (direct 1)
      (object_binding owned (build_call client)) p [q] q x w
      with "H [Hf] [] Hx Hw") as "Hcall"; [by iFrame|done|].
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href (%Heq & [_ Hf] & _ & Hx & Hw)]". subst out. by iFrame.
  Qed.

  Lemma wp_transfer client api p q x w :
    fntbl_entry client (impl_client_one api) -∗ spec 1 api -∗
    format p Automatic [Transfer] -∗ live owned q x -∗ runtime w None -∗
    WP call_pair client p.1 q {{ v, optional_ref owned (Some x) v ∗
      format p Automatic [Transfer] ∗ runtime w None }}.
  Proof.
    iIntros "Hfn Hapi Hf Hx Hw".
    iPoseProof (wp_one with "Hfn Hapi") as "H".
    iPoseProof (run_transfer m runtime (live receiver) (live owned) format (direct 1)
      (object_binding owned (build_call client)) p [q] q x w with "H Hf [] Hx Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href (%Heq & Hf & _ & Hw)]". subst out. by iFrame.
  Qed.

  Variable project : VaList.projection Σ.

  Lemma wp_vbuild_for lang client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    with_format lang (cursor project) (object_binding owned (vcall api)) -∗
    with_format lang (cursor project) (object_binding owned (vcall client)).
  Proof.
    iIntros "#Hfn #Hapi !>" (p v how args loans w Hcover) "Hf Hv Hloans Hmove Hw".
    iPoseProof ("Hapi" $! p v how args loans w with "[//] Hf Hv Hloans Hmove Hw") as "H".
    iApply (wp_forward [("receiver",PtrOp);("values",PtrOp)] client api
      [val_of_loc p.1; val_of_loc v] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_vbuild client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    va_api m runtime receiver owned project api -∗
    va_api m runtime receiver owned project client.
  Proof. exact (wp_vbuild_for format client api). Qed.

  Lemma wp_vbuild_spelled client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    via_copy m runtime receiver owned project api -∗
    via_copy m runtime receiver owned project client.
  Proof.
    iIntros "#Hfn Hapi" (s). iApply (wp_vbuild_for (spelled s) with "Hfn").
    by iApply ("Hapi" $! s).
  Qed.

  Lemma wp_vbuild_null_for lang client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    null_spec m runtime lang (cursor project) NULL_loc (object_binding owned (vcall api)) -∗
    null_spec m runtime lang (cursor project) NULL_loc (object_binding owned (vcall client)).
  Proof.
    iIntros "#Hfn #Hapi !>" (p v mode w saved) "Hf Hv Hw".
    iPoseProof ("Hapi" with "Hf Hv Hw") as "H".
    iApply (wp_forward [("receiver",PtrOp);("values",PtrOp)] client api
      [val_of_loc p.1; val_of_loc v] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_vbuild_null client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    va_null_api m runtime owned project api -∗
    va_null_api m runtime owned project client.
  Proof. exact (wp_vbuild_null_for format client api). Qed.

  Lemma wp_vbuild_null_spelled client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    null_copy m runtime owned project api -∗
    null_copy m runtime owned project client.
  Proof.
    iIntros "#Hfn Hapi" (s). iApply (wp_vbuild_null_for (spelled s) with "Hfn").
    by iApply ("Hapi" $! s).
  Qed.
End Clients.
