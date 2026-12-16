From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Binding Raise BuildInput BuildCall FormatArgs
  UnicodeFormat FormatAlerts MessageLink.
From SnakeEyes.CPython Require Import Thread FormatErrorCode FormatErrorFrame FormatError.
From SnakeEyes.Examples.FormatAlerts Require Import Code Proof.
Require SnakeEyes.CAPI.VaList.

Section Public.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable em : error_format W O E.
  Variable project : VaList.projection Σ.

  Definition entries e api fn get tls :=
    (fntbl_entry api (impl_PyErr_FormatV fn get) ∗
     fntbl_entry get (impl__PyThreadState_GET tls) ∗
     fntbl_entry fn (error_body e))%I.

  Definition services e t :=
    error_services runtime receiver owned em (reset e t) (set_message e t) (FormatError.drop e).

  Theorem wp_PyErr_FormatV e api fn get tls t :
    entries e api fn get tls -∗ thread_access runtime tls t -∗
    services e t -∗ via_list m runtime receiver unicode owned project (format_make e) -∗
    cursor_api m runtime receiver unicode em project api.
  Proof.
    iIntros "(#Hapi & #Hget & #Hfn) Htls Hservice Hmake".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iPoseProof (wp__PyErr_FormatV e fn t with "Hfn") as "Hsteps".
    iPoseProof (link_error m runtime receiver unicode owned em
      (reset e t) (set_message e t) (FormatError.drop e) (BuildCall.cursor args project)
      (cursor_call (format_make e)) (invoke_error fn t)
      with "Hservice Hmake Hsteps") as "#Hbody".
    iIntros "!>" (h f p cls x saved w) "Hcls Hin Hw".
    iApply (wp_format_thread runtime api fn get t h f p w saved with "Hapi Hthread Hw").
    iIntros "Hw". by iApply ("Hbody" with "Hcls Hin Hw").
  Qed.

  Theorem wp_format_client e client api fn get tls t :
    fntbl_entry client (impl_client_list api) -∗
    entries e api fn get tls -∗ thread_access runtime tls t -∗
    services e t -∗ via_list m runtime receiver unicode owned project (format_make e) -∗
    cursor_api m runtime receiver unicode em project client.
  Proof.
    iIntros "Hclient Hentries Htls Hservices Hmake".
    iApply (wp_list m runtime receiver unicode em project client api with "Hclient").
    by iApply (wp_PyErr_FormatV with "Hentries Htls Hservices Hmake").
  Qed.
End Public.
