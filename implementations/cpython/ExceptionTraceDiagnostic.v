From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Text Errors FormattedErrors Metadata
  ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import DiagnosticCall DiagnosticServices DiagnosticLiteral
  UnicodeDiagnostic ExceptionSlotState ExceptionTraceFrame ExceptionTraceReturn
  ExceptionTraceState ExceptionTraceDispatch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition trace_message why :=
  match why with
  | DeleteTrace => ascii "__traceback__ may not be deleted"
  | WrongTraceType => ascii "__traceback__ must be a traceback or None"
  end.

Lemma trace_message_size why : character_count (trace_message why) ≤ max_int i64.
Proof. destruct why; done. Qed.

Section Diagnostic.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Variable extra : iProp Σ.
  Local Notation row := (trace_row site m tab).
  Local Notation physical := (slot_physical site m Trace tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation action := (trace_case γ η site m tab outside extra).

  Definition reporter_state rs w err := (current w rs err ∗ extra)%I.

  (* Only the chosen message needs a decoding path. The same global
     and literal must be returned, also if message allocation fails. *)
  Definition trace_diagnostic e why w rs :=
    (∃ (em : error_format W Id Id) inner receiver owned s u h,
      let model := exceptions_api em in let cls := builtin_class model BadArgument in
      let msg := tb_message e why in let bytes := trace_message why in
      ⌜preserves_error_classes em ∧ literal_effect model cls bytes (bad_trace m why)⌝ ∗
      literal_access model (reporter_state rs) inner receiver cls (tb_type_error e) h msg bytes ∗
      site_input em inner receiver owned s u (tb_report e) msg bytes w)%I.

  Theorem trace_rejected e why w rs input :
    trace_diagnostic e why w rs -∗ action e w rs input (Reject why).
  Proof.
    iIntros "(%em & %inner & %receiver & %owned & %s & %u & %h &
      %Hfacts & #Haccess & Hentries) Harg Hw Hextra".
    destruct Hfacts as [Hkeep Hbad].
    iDestruct ("Haccess" with "[$Hw $Hextra]")
      as "(%Hvalid & [%Hcell [%β Hcell]] & Hcls & Hmsg & Hinner & Hback)".
    iExists h, β. iFrame "Hcell". iSplit; first done. iIntros "Hcell".
    iPoseProof (wp_set_string_once em inner receiver owned s u (tb_report e) h
      (tb_message e why) _ _ _ (trace_message_size why) Hkeep Hvalid
      with "Hentries Hcls Hmsg Hinner") as "Hset".
    iApply (wp_wand with "Hset"). iIntros (_) "(Hcls & Hmsg & Hout)".
    iDestruct "Hout" as (err t Hstep) "Hinner".
    iDestruct ("Hback" with "[Hcell] Hcls Hmsg Hinner") as "[Ht Hextra]".
    { iSplit; first done. by iExists β. }
    iModIntro. iFrame "Harg Hextra". iExists (Raised err), t. iSplit; last by iFrame.
    iPureIntro. exists err. split; first done. by apply Hbad.
  Qed.
End Diagnostic.
