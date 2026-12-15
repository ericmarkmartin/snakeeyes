From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Audit.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Audit.
From SnakeEyes.Examples.Audit Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Lemma wp_tuple client api :
    fntbl_entry client (impl_client_tuple api) -∗
    tuple_api m runtime receiver api -∗ tuple_api m runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p h event args w saved Hready) "Hp Hh Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[//] Hp Hh Hw").
  Qed.

  Lemma wp_empty client api :
    fntbl_entry client (impl_client_empty api) -∗
    empty_api m runtime api -∗ empty_client m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p event w saved) "Hp Hw".
    iPoseProof ("Hapi" with "Hp Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha". iApply @wp_value.
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. by iFrame.
  Qed.

  (* Both generated clients satisfy the same contract including a
     saved exception, despite using different public entry points. *)
  Lemma wp_empty_tuple client api :
    fntbl_entry client (impl_client_empty_tuple api) -∗
    tuple_api m runtime receiver api -∗ empty_client m runtime client.
  Proof.
    iIntros "Hfn Hapi".
    iPoseProof (tuple_as_empty m runtime receiver api with "Hapi") as "H".
    iApply (wp_empty with "Hfn H").
  Qed.
  Lemma wp_object client api pack null_item :
    fntbl_entry client (impl_client_object api) -∗
    single_api m runtime receiver pack null_item api -∗
    single_api m runtime receiver pack null_item client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q h event obj w saved Hready) "Hp Hq Hh Hw".
    iPoseProof ("Hapi" $! p q h event obj w saved with "[//] Hp Hq Hh Hw") as "Hcall".
    iApply (wp_forward [("event", PtrOp); ("format", PtrOp); ("value", PtrOp)]
      client api [val_of_loc p.1; val_of_loc q.1; val_of_loc h] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.
End Clients.
