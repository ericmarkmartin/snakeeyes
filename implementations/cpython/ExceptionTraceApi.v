From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable ExceptionSlot ExceptionFields.
Require SnakeEyes.CAPI.TraceSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSlotState
  ExceptionSlotDrop ExceptionSlotEffect ExceptionTraceFrame ExceptionTraceState
  ExceptionTraceProfile ExceptionTraceDispatch ExceptionTraceCounts
  ExceptionTraceCommit ExceptionTraceDiagnostic.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.SlotAccess.

Section API.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Variable extra : iProp Σ.
  Local Notation src := (owner site).
  Local Notation old w := (traceback (view m) w src).
  Local Notation row := (trace_row site m tab).
  Local Notation physical := (trace_machine site m tab outside extra).
  Local Notation current := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation runtime := (ExceptionSlot.visible γ η site m Trace physical).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).
  Local Notation receiver := (ExceptionSlot.receiver γ site tab (λ _, emp%I)).
  Local Notation eligible w := (instance_of (view m) w src = Some src).
  Local Notation last := (slot_final γ η site m Trace tab outside row).
  Local Notation dropped := (slot_after γ η site m Trace tab outside row).

  (* No diagnostic service is required on an accepted assignment.
     No field-write or reference entry is required on rejection. *)
  Definition trace_service e w rs (op : action Id) :=
    match op with
    | Reject why => trace_diagnostic γ η site m tab outside extra e why w rs
    | Store new =>
      (∃ inc immortal dealloc t, ⌜commit m Trace src new w t⌝ ∗
        traceback_references e inc immortal dealloc ∗
        quiet_drop site m Trace row t None (old w) ∗
        last dealloc (old w) t rs None (dropped t rs None (old w)))%I
    end.

  Theorem wp_PyException_SetTraceback api e getter cls check w rs input :
    trace_profile site m tab e cls check w ->
    traceback_entries api e -∗ trace_tests e getter -∗
    trace_service e w rs (classify m check w input) -∗
    TraceSlot.writing γ η site m tab physical (λ _, emp%I) api w rs input.
  Proof.
    iIntros (Hprofile) "Hapi Htests Hstep".
    iApply (wp_trace_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hprofile with "Hapi Htests").
    destruct (classify m check w input) as [why|new] eqn:Hchoice.
    - by iApply (trace_rejected with "Hstep").
    - iDestruct "Hstep" as (inc immortal dealloc t Hcommit) "(Hrefs & Hquiet & Hlast)".
      have Hselect : ∀ x, new = Some x -> input = Some x.
      { intros x Heq. subst new. by apply (selected m check w input x). }
      by iApply (trace_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hselect Hcommit
        with "Hrefs Hquiet Hlast").
  Qed.

  Definition trace_services e cls check :=
    (□ ∀ w rs input, ⌜eligible w⌝ -∗
      ⌜trace_profile site m tab e cls check w⌝ ∗
      trace_service e w rs (classify m check w input))%I.

  Theorem trace_setter api e getter cls check :
    traceback_entries api e -∗ trace_tests e getter -∗ trace_services e cls check -∗
    TraceSlot.setter γ η site m tab physical (λ _, emp%I) api.
  Proof.
    iIntros "#Hapi #Htests #Hservice !>" (w rs input) "Hok".
    iDestruct ("Hservice" $! w rs input with "Hok") as "[%Hprofile Hservice']".
    by iApply (wp_PyException_SetTraceback _ _ _ _ _ _ _ _ Hprofile
      with "Hapi Htests Hservice'").
  Qed.

  Theorem wp_client_set_trace client api e get_type cls check :
    (∀ w x ex, instance_of (view m) w x = Some ex -> x = src ∧ ex = src) ->
    fntbl_entry client (impl_client_set_trace api) -∗
    traceback_entries api e -∗ trace_tests e get_type -∗ trace_services e cls check -∗
    set_trace_spec m runtime own client.
  Proof.
    iIntros (Honly) "Hfn Hapi Htests Hservice".
    iApply (TraceSlot.setter_api γ η site m tab physical (λ _, emp%I) _ Honly).
    iApply (SlotAccess.wp_trace_setter with "Hfn").
    by iApply (trace_setter with "Hapi Htests Hservice").
  Qed.

  Theorem trace_getter api e :
    exception_reads Trace api e -∗
    ExceptionSlot.getter γ η site m Trace tab physical (λ _, emp%I) api.
  Proof.
    iIntros "#Hapi !>" (w rs err) "_ Hself [Hs [Hfields Hextra]]".
    iPoseProof (wp_PyException_GetTraceback site m tab γ η outside api e w rs err
      with "Hapi Hself [$Hs $Hfields]") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & $ & [$ $])". done.
  Qed.

  Theorem wp_client_get_trace client api e :
    Iris.ExceptionSlot.identifies site m ->
    fntbl_entry client (impl_client_trace api) -∗ exception_reads Trace api e -∗
    getter_spec m runtime receiver own Trace client.
  Proof.
    iIntros (Hid) "Hfn Hapi". iApply (getter_api with "[Hfn Hapi]"); first done.
    iApply (SlotAccess.wp_getter γ η site m tab physical (λ _, emp%I)
      Trace client api with "Hfn"). by iApply (trace_getter with "Hapi").
  Qed.
End API.
