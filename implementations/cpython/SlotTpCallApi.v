From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.CAPI Require Import Ternary Reference Exception.
From SnakeEyes.CPython Require Import Thread Indicator MethodDispatch MethodLookupFrame
  MethodLookupModel MethodLookup SlotTpCallFrame SlotTpCall SlotTpLookup
  SlotTpCallModel SlotTpCallService.
Require SnakeEyes.CPython.ExceptionCode.

Section API.
  Context `{!refinedcG Σ} {W Slot E A : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable invoke : method_target Id -> A -> effect W Id E.
  Variable missing : Id -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target : loc -> method_target Id -> iProp Σ.
  Variable args : loc -> loc -> A -> iProp Σ.
  Variable returns : val -> Prop.
  Variable class : W -> E -> loc.
  Variable e : st_symbols.
  Variable g : required_symbols.
  Variable t : loc.
  Local Notation name := (st_name (st_runtime e)).
  Local Notation hooks := (st_hooks methods invoke missing runtime receiver owned target args returns class e g t).
  Local Notation post := (st_outcome methods invoke missing runtime receiver owned args returns).

  (* All code up to the actual type table search and descriptor actions.
     Thread reads for both slot entry and PyErr_Occurred use the same
     TLS location and observe the same interpreter state. *)
  Definition st_code api ml tls current :=
    (⌜required_maybe g = ml_lookup ml⌝ ∗ st_entries e api ∗
     fntbl_entry (st_get e) (ExceptionCode.impl__PyThreadState_GET tls) ∗
     fntbl_entry (st_lookup e) (required_body g) ∗ lookup_code ml ∗
     fntbl_entry (required_probe g) (ExceptionCode.impl_PyErr_Occurred current (st_get e)) ∗
     fntbl_entry current (ExceptionCode.impl__PyErr_Occurred (ml_type ml)))%I.

  Definition st_actions_with (calls : iProp Σ) ml tls (desc : loc -> Id -> iProp Σ) locate :=
    (thread_access runtime tls t ∗ indicator_access runtime class t ∗
     search_entries methods call_name runtime receiver desc ml name ∗
     descriptor_entries methods call_name runtime receiver desc target locate ml ∗
     st_absent methods missing runtime receiver e g ∗ st_target_live runtime target ∗
     calls ∗
     drop_target_spec methods runtime target (st_dec e))%I.

  Definition st_actions := st_actions_with
    (st_invoke_spec invoke runtime receiver owned target args returns e t).

  Lemma st_link_with calls api ml tls current desc locate :
    st_code api ml tls current -∗ st_actions_with calls ml tls desc locate -∗
    st_entries e api ∗ thread_get runtime (st_get e) t ∗
    st_hooks_with methods missing runtime receiver target class e g t calls.
  Proof.
    iIntros "(%Hsym & Hentry & #Htls & #Hrequired & #Hlookup & #Hprobe & #Hpending)
      (#Haccess & #Hindicator & #Hsearch & #Hdesc & Hmiss & Hlive & Hcall & Hdrop)".
    iPoseProof (wp__PyThreadState_GET with "Htls Haccess") as "#Hget".
    iAssert (fntbl_entry (ml_type ml) ExceptionCode.impl_Py_TYPE) as "#Htype".
    { iDestruct "Hlookup" as "(_ & $ & _)". }
    iFrame "Hentry Hget". rewrite /st_hooks_with Hsym.
    iFrame "Hrequired Hindicator Hmiss Hlive Hcall Hdrop". iSplit.
    - by iApply (wp_lookup_maybe_method with "Hlookup Hsearch Hdesc").
    - by iApply (wp_PyErr_Occurred with "Hprobe Hpending Htype Hget Hindicator").
  Qed.

  Lemma st_link api ml tls current desc locate :
    st_code api ml tls current -∗ st_actions ml tls desc locate -∗
    st_entries e api ∗ thread_get runtime (st_get e) t ∗ hooks.
  Proof. apply st_link_with. Qed.

  Theorem wp_slot_method_at api ml tls current desc locate p x a k input w :
    returns (val_of_loc NULL_loc) ->
    st_code api ml tls current -∗
    st_actions_with (st_reachable methods invoke runtime receiver owned target args returns e t
      p x a k input w) ml tls desc locate -∗
    receiver p x -∗ args a k input -∗ runtime w None -∗
    WP call_three api p (val_of_loc a) k {{ post p x a k input w }}.
  Proof.
    iIntros (Hnull) "Hcode Hactions Hp Ha Hw".
    iDestruct (st_link_with with "Hcode Hactions") as "(Hentry & #Hthread & Hhooks)".
    iApply (wp_slot_tp_call with "Hentry").
    iPoseProof ("Hthread" $! w None) as "#Hget".
    iApply ("Hget" with "Hw"). iIntros "Hw".
    iExists t. iSplit; first done.
    by iApply (st_lookup_service_at with "Hhooks Hp Ha Hw").
  Qed.

  Theorem wp_slot_method api p x a k input w :
    returns (val_of_loc NULL_loc) ->
    st_entries e api -∗ thread_get runtime (st_get e) t -∗ hooks -∗
    receiver p x -∗ args a k input -∗ runtime w None -∗
    WP call_three api p (val_of_loc a) k {{ post p x a k input w }}.
  Proof.
    iIntros (Hnull) "Hentry #Hthread Hhooks Hp Ha Hw".
    iApply (wp_slot_tp_call with "Hentry").
    iPoseProof ("Hthread" $! w None) as "#Hget".
    iApply ("Hget" with "Hw"). iIntros "Hw".
    iExists t. iSplit; first done.
    by iApply (st_lookup_service with "Hhooks Hp Ha Hw").
  Qed.
End API.
