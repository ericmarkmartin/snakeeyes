From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI.
From SnakeEyes.Iris Require Import Contract ThreadAPI.
From SnakeEyes.CAPI Require Import Binding Unary Nullary ThreadAPI.
From SnakeEyes.CPython Require Import Fields Thread GCInterpreter ThreadGet ThreadInfoCode
  ThreadInfo ThreadInterpreter ThreadQuery.
From SnakeEyes.Examples.ThreadAPI Require Import Code Proof.

Section Clients.
  Context {W I : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> iProp Σ.
  Variable handles : state_handles T I.

  Theorem wp_client_thread client api tls :
    fntbl_entry client (impl_client_thread api) -∗
    current_entries api tls -∗ current_state_access model worker runtime handles tls -∗
    thread_api model worker runtime handles client.
  Proof.
    iIntros "Hclient Hapi Hopen". iApply (wp_thread with "Hclient").
    by iApply (wp_attached_thread with "Hapi Hopen").
  Qed.

  Theorem wp_client_interpreter client api tls :
    fntbl_entry client (impl_client_interpreter api) -∗
    interpreter_entries api tls -∗ current_interp_access model worker runtime handles tls -∗
    interpreter_api model worker runtime handles client.
  Proof.
    iIntros "Hclient Hapi Hopen". iApply (wp_interpreter with "Hclient").
    by iApply (wp_attached_interpreter with "Hapi Hopen").
  Qed.

  Theorem wp_client_owner client api :
    fntbl_entry client (impl_client_owner api) -∗
    fntbl_entry api impl_PyThreadState_GetInterpreter -∗ owner_access model worker runtime handles -∗
    thread_owner_api model worker runtime handles client.
  Proof.
    iIntros "Hclient Hapi Hopen". iApply (wp_owner with "Hclient").
    by iApply (wp_state_owner with "Hapi Hopen").
  Qed.

  Theorem wp_client_thread_id client api :
    fntbl_entry client (impl_client_thread_id api) -∗
    fntbl_entry api impl_PyThreadState_GetID -∗ state_number_access model worker runtime handles -∗
    thread_id_api model worker runtime handles client.
  Proof.
    iIntros "Hclient Hapi Hopen". iApply (wp_thread_id with "Hclient").
    by iApply (wp_state_number with "Hapi Hopen").
  Qed.

  Theorem wp_client_interpreter_id client api exc msg set :
    fntbl_entry client (impl_client_interpreter_id api) -∗
    fntbl_entry api (impl_PyInterpreterState_GetID exc msg set) -∗ interp_number_access model worker runtime handles -∗
    interpreter_id_api model worker runtime handles client.
  Proof.
    iIntros "Hclient Hapi Hopen". iApply (wp_interpreter_id with "Hclient").
    by iApply (wp_interpreter_number with "Hapi Hopen").
  Qed.

  Theorem wp_client_current_id client get read tls t i w :
    attached_thread model worker t i w ->
    fntbl_entry client (impl_client_current_id get read) -∗
    current_entries get tls -∗ fntbl_entry read impl_PyThreadState_GetID -∗
    current_state_access model worker runtime handles tls -∗
    state_number_access model worker runtime handles -∗ runtime w -∗
    WP Call (Val client) [] {{ v,
      ⌜val_to_Z v u64 = Some (state_number model t)⌝ ∗ runtime w }}.
  Proof.
    iIntros (Hattached) "Hclient Hget Hread Htls Hid Hw".
    iApply (wp_current_id model worker runtime handles _ _ _ t i w Hattached
      with "Hclient [Hget Htls] [Hread Hid] Hw").
    - by iApply (wp_attached_thread with "Hget Htls").
    - by iApply (wp_state_number with "Hread Hid").
  Qed.
End Clients.

(* A caller with the two actual fields can also use the client without
   a scheduler model, for instance while proving a larger runtime body. *)
Theorem wp_current_id_fields `{!refinedcG Σ} client get read tls t n :
  fntbl_entry client (impl_client_current_id get read) -∗
  current_entries get tls -∗ fntbl_entry read impl_PyThreadState_GetID -∗
  thread_cell tls t -∗ state_id t n -∗
  WP Call (Val client) [] {{ v, ⌜val_to_Z v u64 = Some n⌝ ∗
    thread_cell tls t ∗ state_id t n }}.
Proof.
  iIntros "Hclient Hget Hread Htls Hid".
  iAssert (loc_in_bounds t 0) as "#Ht".
  { iDestruct "Hid" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
  iApply (wp_nullary with "Hclient"). iIntros (blocks).
  rewrite /subst_stmt /subst_l /subst /=. wps_bind.
  iApply wp_call_bind. iApply @wp_value. simpl.
  iPoseProof (wp_PyThreadState_Get with "Hget Ht Htls") as "Hget".
  iApply (wp_wand with "Hget"). iIntros (v) "[-> Htls]".
  iPoseProof (wp_PyThreadState_GetID with "Hread Hid") as "Hread".
  iApply (wp_wand with "Hread"). iIntros (r) "[%Hr Hid]". iApply wps_return. by iFrame.
Qed.
