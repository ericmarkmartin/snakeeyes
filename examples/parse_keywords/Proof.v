From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text ParseArgs ParseKeywords.
From SnakeEyes.Iris Require Import Contract ParseArgs ParseKeywords.
From SnakeEyes.CAPI Require Import Reference AsciiConversion Forward ParseArgs ParseKeywords.
From SnakeEyes.Examples.ParseKeywords Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable m : keyword_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation parse := (keyword_api live address m runtime receiver).
  Local Notation cursor := (keyword_list_api live address m runtime receiver).

  Lemma wp_pair client api :
    fntbl_entry client (impl_client_pair api) -∗ parse 2 api -∗ parse 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k f ns a ps vs p bytes names arg kw w Hok)
      "Hh Hk Hf Hns Ha Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs p bytes names arg kw w with
      "[//] Hh Hk Hf Hns Ha Hp Hw") as "H".
    destruct Hok as [_ [_ Houtputs]]. destruct ps as [|x [|y [|z rest]]]; try done.
    iApply (wp_forward [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
      ("first",PtrOp);("second",PtrOp)] client api
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;val_of_loc x;val_of_loc y]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_triple client api :
    fntbl_entry client (impl_client_triple api) -∗ parse 3 api -∗ parse 3 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k f ns a ps vs p bytes names arg kw w Hok)
      "Hh Hk Hf Hns Ha Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs p bytes names arg kw w with
      "[//] Hh Hk Hf Hns Ha Hp Hw") as "H".
    destruct Hok as [_ [_ Houtputs]]. destruct ps as [|x [|y [|z [|u rest]]]]; try done.
    iApply (wp_forward [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
      ("first",PtrOp);("second",PtrOp);("third",PtrOp)] client api
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;val_of_loc x;val_of_loc y;val_of_loc z]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_list project n client api :
    fntbl_entry client (impl_client_keywords_v api) -∗
    cursor project n api -∗ cursor project n client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k f ns a ps vs p bytes names arg kw w Hok)
      "Hh Hk Hf Hns Ha Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs p bytes names arg kw w with
      "[//] Hh Hk Hf Hns Ha Hp Hw") as "H".
    iApply (wp_forward [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
      ("cursor",PtrOp)] client api
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;val_of_loc a]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.
End Clients.
