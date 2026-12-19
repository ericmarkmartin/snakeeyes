From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextActions ContextCases
  ExceptionFields ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary HandleTable.
From SnakeEyes.CPython Require Import Probe ReleaseCode GCHeader GCLinks GCType GCParticipation
  FinalizerFromDealloc FinalizerGate FinalizerTail FinalizerDispatch FinalizerRun
  ExactCounts ExactLast ExactFinalizer ExceptionFieldPromote ExceptionArgsWrite
  ArgumentDropPlan ArgumentDropQueue ArgumentExactFields ArgumentCallback ArgumentPayloadCode
  ArgumentPayloadAccess ArgumentPayloadRelease.

Local Open Scope Z_scope.

Record payload_env := PayloadEnv {
  ap_destroy : loc;
  ap_finalize : addr;
  ap_call : loc;
  ap_replace : loc;
  ap_free : loc;
  ap_symbols : finalizer_symbols;
  ap_env : finalize_env
}.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Variable e : payload_env.

  Definition payload_entries get set drop inc :=
    (fntbl_entry (ap_destroy e) (impl_argument_payload_dealloc (ap_call e) (ap_free e) drop) ∗
     fntbl_entry (fn_loc (ap_finalize e)) (impl_argument_payload_finalize (ap_replace e)) ∗
     replace_entries (ap_replace e) get set drop inc ∗
     from_dealloc_entries (ap_call e) (ap_symbols e) ∗
     finalize_entries (ff_call (ap_symbols e)) (ap_env e) ∗
     fntbl_entry (ff_test (ap_symbols e)) impl__Py_IsImmortal)%I.

  Definition payload_class ty flags :=
    (finalize_slot ty (Some (ap_finalize e)) ∗ collector_flags ty flags)%I.

  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation own := (payload_words (ptr payload) (ptr src) (ptr target) (ptr spare)).

  (* The fixture has no GC header. The second check of the incoming
     references uses the graph after the nested setter and both drops. *)
  Theorem wp_argument_finalize get set drop code cast inc xdec dealloc ty flags order :
    have_gc flags = false ->
    payload_entries get set drop inc -∗
    exception_reads Args get code -∗ args_writes set cast inc xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗
    type_word (ptr payload) ty -∗ payload_class ty flags -∗ own -∗
    payload_dying γ η tab order -∗ argument_cell tab published -∗
    WP call_ptr (ap_call e) (ptr payload) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ returned_payload γ η tab order ∗
      type_word (ptr payload) ty ∗ payload_class ty flags ∗ own ∗ argument_cell tab disposed }}.
  Proof.
    iIntros (Hgc) "(_ & Hfn & Hreplace & Hapi & Henv & Htest) Hget Hset Hdrop
      Htype [Hslot Hflags] Hwords Hdying Hrow".
    have Hskip : skip_finalizer flags (Numeric 0) = false by rewrite /skip_finalizer Hgc.
    have Hlive : object_at active payload closure by done.
    have Hlast : exact_last argument_outside argument_fixed active (ledger order) payload.
    { repeat split. apply last_payload. }
    have Hn : exact_value argument_outside argument_fixed final
      (register (ledger order) (Some payload)) payload = 1.
    { apply exact_one. repeat split. apply no_escape. }
    set Q := (own ∗ argument_cell tab disposed)%I.
    iPoseProof (wp_exact_finalizer γ η argument_outside argument_fixed ptr
      (ap_call e) (ap_symbols e) (ap_env e) payload ty (ap_finalize e) flags (Numeric 0)
      active published (ledger order) None closure final disposed (ledger order) None closure
      1 (type_word (ptr payload) ty) Q Hskip Hlive Hlast ArgumentDisposal.dying Hn ltac:(done)
      with "[] Hapi Henv Htest Hdying [Htype Hslot Hflags] [Hfn Hreplace Hget Hset Hdrop Hrow Hwords]") as "H".
    - iApply finalizer_full.
    - rewrite /finalizer_resources /= /finalizer_flags Hgc. by iFrame.
    - iIntros "Hw Hview".
      iPoseProof (wp_replace_args γ η tab (ap_replace e) get set drop code cast inc xdec
        dealloc order with "Hreplace Hget Hset Hdrop Hrow Hw") as "H".
      iPoseProof (wp_payload_finalize (fn_loc (ap_finalize e)) (ap_replace e) (ptr payload)
        (ptr src) (ptr target) (ptr spare) _ with "Hfn Hwords H") as "H".
      iApply (wp_wand with "H"). iIntros (_) "(Hwords & Hrow & Hw)". by iFrame.
    - iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hview & $)".
      iEval (rewrite /finalizer_resources /= /finalizer_flags Hgc) in "Hview".
      iDestruct "Hview" as "($ & $ & $ & _)".
  Qed.
End Dispatch.
