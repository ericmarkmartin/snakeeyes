From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BuildValue.
From SnakeEyes.Iris Require Import BuildValue.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward ObjectCall Reference BuildValue.
From SnakeEyes.Examples.BuildValue Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : build_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation spec := (build_api m runtime receiver owned).

  Lemma wp_empty client api :
    fntbl_entry client (impl_client_empty api) -∗
    spec 0 api -∗ spec 0 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p vs how args loans w Hcover) "Hf %Hv Hloans Hmove Hw".
    destruct Hv as [Heq Hlen]. destruct vs; last done.
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hf [] Hloans Hmove Hw").
    done.
  Qed.

  Lemma wp_one client api :
    fntbl_entry client (impl_client_one api) -∗
    spec 1 api -∗ spec 1 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p vs how args loans w Hcover) "Hf %Hv Hloans Hmove Hw".
    destruct Hv as [Heq Hlen]. destruct vs as [|h [|h' tail]]; try done.
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[//] Hf [] Hloans Hmove Hw").
    done.
  Qed.

  Lemma wp_two client api :
    fntbl_entry client (impl_client_two api) -∗
    spec 2 api -∗ spec 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p vs how args loans w Hcover) "Hf %Hv Hloans Hmove Hw".
    destruct Hv as [Heq Hlen]. destruct vs as [|a [|b [|c tail]]]; try done.
    iApply (wp_forward_three _ _ PtrOp with "Hfn"); [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "[//] Hf [] Hloans Hmove Hw"). done.
  Qed.

  Lemma wp_one_null client api :
    fntbl_entry client (impl_client_one api) -∗
    null_api m runtime owned api -∗ null_api m runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p vs mode w saved) "Hf %Hv Hw".
    destruct Hv as [-> _]. iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "Hf [] Hw"). done.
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

  Lemma wp_vbuild client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    va_api m runtime receiver owned project api -∗
    va_api m runtime receiver owned project client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v how args loans w Hcover) "Hf Hv Hloans Hmove Hw".
    iPoseProof ("Hapi" $! p v how args loans w with "[//] Hf Hv Hloans Hmove Hw") as "H".
    iApply (wp_forward [("receiver",PtrOp);("values",PtrOp)] client api
      [val_of_loc p.1; val_of_loc v] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_vbuild_null client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    va_null_api m runtime owned project api -∗
    va_null_api m runtime owned project client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v mode w saved) "Hf Hv Hw".
    iPoseProof ("Hapi" with "Hf Hv Hw") as "H".
    iApply (wp_forward [("receiver",PtrOp);("values",PtrOp)] client api
      [val_of_loc p.1; val_of_loc v] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.
End Clients.
