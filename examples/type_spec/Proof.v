From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo TypeSpec.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward Status TypeSpec.
From SnakeEyes.Examples.TypeSpec Require Import Code.

Definition constructor_client how :=
  match how with
  | FromSpec => impl_client_from_spec
  | WithBases => impl_client_with_bases
  | FromModule => impl_client_from_module
  | FromMeta => impl_client_from_metaclass
  end.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : creation_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned raw : loc -> O -> iProp Σ.
  Variable payloads : declaration loc -> iProp Σ.

  Local Notation api_spec := (construct_api model runtime receiver owned payloads).

  Theorem wp_constructor how client api :
    fntbl_entry client (constructor_client how api) -∗ api_spec how api -∗
    api_spec how client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([meta m spec bases] req w Hargs) "Hin Hw".
    iPoseProof ("Hapi" with "[] Hin Hw") as "H"; first done.
    destruct how.
    - by iApply (wp_forward_ptr with "Hfn H").
    - by iApply (wp_forward_pair with "Hfn H").
    - iApply (wp_forward_three _ _ PtrOp with "Hfn H");
        [apply val_of_loc_n_length|apply mem_cast_id_loc].
    - iApply (wp_forward [("meta",PtrOp); ("module",PtrOp); ("spec",PtrOp); ("bases",PtrOp)]
        client api [val_of_loc meta; val_of_loc m; val_of_loc spec; val_of_loc bases] with "Hfn H");
        [check_forwarder|check_arguments].
  Qed.

  Theorem wp_ready client api :
    fntbl_entry client (impl_client_ready api) -∗ ready_api model runtime raw api -∗
    ready_api model runtime raw client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w Hok) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.
End Clients.
