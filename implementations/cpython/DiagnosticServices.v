From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Errors FormattedErrors.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Unary Binary Ternary CString Binding Reference ObjectCall
  Codecs Errors.
From SnakeEyes.CPython Require Import Thread DiagnosticCode DiagnosticString.
From SnakeEyes.Examples.Errors Require Import Code Proof.

Section Services.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation model := (exceptions_api em).
  Local Notation decode := (decode_call (message_codec model) UTF8 None).
  Local Notation valid := (class_valid (exceptions model)).

  (* The class need only remain valid across successful UTF-8 conversion.
     The setter and release may then alter the state and the indicator. *)
  Definition preserves_error_classes :=
    ∀ cls bytes w msg after, valid w cls ->
      decode bytes w (Returned msg) after -> valid after cls.

  Definition install_text e t : binding Σ (loc * loc) unit :=
    projected_binding (λ a, call_three (str_set e) t (val_of_loc a.1) a.2) (λ _, tt).

  Definition release_text e : binding Σ loc unit :=
    projected_binding (call_ptr (str_drop e)) (λ _, tt).

  Definition message_actions e t :=
    (MessageError.test_spec runtime owned wp_if_precond ∗
     MessageError.set_spec em runtime receiver owned (install_text e t) ∗
     MessageError.release_spec em runtime owned (release_text e))%I.

  Definition string_services e t :=
    (unsized_spec (message_codec model) runtime owned (DecodeText UTF8) (str_decode e) ∗
     message_actions e t)%I.

  Definition decode_message e p bytes w : iProp Σ :=
    (WP call_ptr (str_decode e) p {{ v,
      cstring p bytes ∗ object_post runtime owned (decode bytes w) v }})%I.

  (* A fixed diagnostic needs the decoder only for its own literal.
     This also admits the bounded path through PyUnicode_FromString
     without assuming a setter for that function's overflow branch. *)
  Lemma wp_install_text_call e fn t h p cls bytes w :
    preserves_error_classes -> valid w cls ->
    fntbl_entry fn (string_body e) -∗ message_actions e t -∗
    receiver h cls -∗ decode_message e p bytes w -∗
    WP call_three fn t (val_of_loc h) p {{ _, receiver h cls ∗ cstring p bytes ∗
      raised_post runtime (set_string model cls bytes w) }}.
  Proof.
    iIntros (Hkeep Hcls) "Hfn (#Hprobe & #Hset & #Hdrop) Hcls Hrun".
    iApply (wp__PyErr_SetString with "Hfn").
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hp Hout]".
    iDestruct "Hout" as ([msg|err] decoded Hdecode) "[Hmsg Hw]".
    - iDestruct "Hmsg" as (q [Hv Hnz]) "Hmsg".
      iDestruct ("Hprobe" with "Hmsg Hw") as "(Htest & Hmsg & Hw)".
      iRight. iExists q. iFrame "Htest". iSplit; first by iPureIntro; split; [done|intros ->].
      iPoseProof ("Hset" with "Hcls Hmsg Hw") as "Hinstall".
      iApply (wp_wand with "Hinstall"). iIntros (u) "(Hcls & Hmsg & Hout)".
      iDestruct "Hout" as (err mid Hinstall) "Hw".
      destruct Hinstall as [[_ Hset]|[Hinvalid _]]; last by exfalso; apply Hinvalid; exact (Hkeep _ _ _ _ _ Hcls Hdecode).
      iPoseProof ("Hdrop" with "Hmsg Hw") as "Hrelease".
      iApply (wp_wand with "Hrelease"). iIntros (r) "Hout".
      iDestruct "Hout" as (after Hrelease) "Hw".
      iFrame "Hcls Hp". iExists err, after. iFrame. iPureIntro.
      exact (Message _ _ _ _ _ _ _ _ _ Hdecode Hset Hrelease).
    - iDestruct "Hmsg" as %Hv. iLeft. iFrame "Hcls Hp". iSplit; first done.
      iExists err, decoded. iFrame. iPureIntro. by apply InvalidMessage.
  Qed.

  Lemma wp_install_text e fn t h p cls bytes w :
    preserves_error_classes -> valid w cls ->
    fntbl_entry fn (string_body e) -∗ string_services e t -∗
    receiver h cls -∗ cstring p bytes -∗ runtime w None -∗
    WP call_three fn t (val_of_loc h) p {{ _, receiver h cls ∗ cstring p bytes ∗
      raised_post runtime (set_string model cls bytes w) }}.
  Proof.
    iIntros (Hkeep Hcls) "Hfn [Hdecode Hactions] Hcls Hp Hw".
    iApply (wp_install_text_call _ _ _ _ _ _ _ _ Hkeep Hcls with "Hfn Hactions Hcls").
    iEval (rewrite /unsized_spec /Iris.Codecs.unsized_spec -object_call_equiv) in "Hdecode".
    by iApply ("Hdecode" with "Hp Hw").
  Qed.

  Definition string_entries e api fn get tls :=
    (fntbl_entry api (impl_PyErr_SetString fn get) ∗
     fntbl_entry get (impl__PyThreadState_GET tls) ∗ fntbl_entry fn (string_body e))%I.

  Theorem wp_set_string_input e api fn get tls t h p cls bytes w :
    preserves_error_classes -> valid w cls ->
    string_entries e api fn get tls -∗ thread_access runtime tls t -∗ message_actions e t -∗
    receiver h cls -∗ runtime w None -∗
    (runtime w None -∗ decode_message e p bytes w) -∗
    WP call_pair api h p {{ _, receiver h cls ∗ cstring p bytes ∗
      raised_post runtime (set_string model cls bytes w) }}.
  Proof.
    iIntros (Hkeep Hcls) "(Hapi & Hget & Hfn) Htls Hactions Hcls Hw Hdecode".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iApply (wp_string_thread with "Hapi Hthread Hw"). iIntros "Hw".
    by iApply (wp_install_text_call _ _ _ _ _ _ _ _ Hkeep Hcls
      with "Hfn Hactions Hcls (Hdecode Hw)").
  Qed.

  Theorem wp_PyErr_SetString e api fn get tls t :
    preserves_error_classes ->
    string_entries e api fn get tls -∗ thread_access runtime tls t -∗
    string_services e t -∗ set_string_spec model runtime receiver api.
  Proof.
    iIntros (Hkeep) "#Hentries #Htls [Hdecode #Hactions]".
    iEval (rewrite /unsized_spec /Iris.Codecs.unsized_spec -object_call_equiv) in "Hdecode".
    iDestruct "Hdecode" as "#Hdecode".
    iIntros "!>" (h p cls bytes w Hcls) "Hcls Hp Hw".
    iApply (wp_set_string_input _ _ _ _ _ _ _ _ _ _ _ Hkeep Hcls
      with "Hentries Htls Hactions Hcls Hw"). iIntros "Hw".
    by iApply ("Hdecode" with "Hp Hw").
  Qed.

  Theorem wp_client_set_string e client api fn get tls t :
    preserves_error_classes ->
    fntbl_entry client (impl_client_set_string api) -∗
    string_entries e api fn get tls -∗ thread_access runtime tls t -∗
    string_services e t -∗ set_string_spec model runtime receiver client.
  Proof.
    iIntros (Hkeep) "Hclient Hapi Htls Hservices".
    iApply (wp_set_string with "Hclient").
    by iApply (wp_PyErr_SetString with "Hapi Htls Hservices").
  Qed.
End Services.
