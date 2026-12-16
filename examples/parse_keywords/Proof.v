From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text ParseArgs ParseKeywords.
From SnakeEyes.Iris Require Import Contract ParseArgs ParseKeywords.
From SnakeEyes.CAPI Require Import Reference AsciiConversion Forward ParseArgs ParseKeywords OutputCall.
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

Section Retained.
  Context `{!refinedcG Σ}.

  (* The generated client reloads only the second destination after
     success. In particular a failed call may leave a stale word. *)
  Lemma wp_keyword_ref client api promote h k f ns p q r Φ :
    fntbl_entry client (impl_client_keyword_ref promote api) -∗
    WP keyword_call supplied api (h,k,f,ns,tt,[p;q;r]) {{ branch q promote Φ }} -∗
    WP keyword_call supplied client (h,k,f,ns,tt,[p;q;r]) {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_output_call q promote Φ
      [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
       ("first",PtrOp);("second",PtrOp);("third",PtrOp)] 5 _ api client
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;
       val_of_loc p;val_of_loc q;val_of_loc r] "second" with "Hfn Hcall");
      [check_output_call|check_arguments|done|done].
  Qed.
End Retained.
