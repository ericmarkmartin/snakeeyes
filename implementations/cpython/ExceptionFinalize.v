From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge ExceptionFields.
From SnakeEyes.Iris Require Import Ownership CountedGraph RegisteredContext.
Require SnakeEyes.Iris.ContextField.
From SnakeEyes.CAPI Require Import Unary HandleTable HandleDrop.
From SnakeEyes.CPython Require Import Immortal ReleaseCode ReferenceCounts ReleaseCounts
  ExceptionFieldCell ExceptionContextState ExceptionContextDrop ExceptionSharedClear
  ExceptionDyingCounts FinalizerMark FinalizerGate FinalizerDispatch FinalizerFromDealloc
  FinalizerRun SuspendedIndicator.

Local Open Scope Z_scope.

Section Finalize.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation graph := (ContextEdge.heap site).
  Local Notation dormant := (context_dying γ η site m tab outside src).
  Local Notation ledger := (storage γ η site get).
  Local Notation indicator := (indicator_cells (at_pointer tab (λ _, emp%I))).
  Local Notation rest old rs :=
    (other_counts (address tab) (λ _, outside) (graph old) rs src).
  Local Notation cleared := (exception_cell self (Link ContextLink) (val_of_loc NULL_loc)).

  Lemma clear_ledger w t rs err x :
    get w = Some x -> get t = None -> ledger w rs err ==∗ ledger t rs err.
  Proof.
    iIntros (Hw Ht) "Hledger".
    iMod (RegisteredContext.exchange γ η site get w t rs err None Ht with "Hledger []")
      as "[Hledger Hx]"; first done.
    rewrite Hw. iDestruct "Hledger" as "[(Hstore & Hvar & Herr) Hfact]".
    iMod (root_release with "Hstore Hx") as "Hstore".
    rewrite /register indicator_drop. by iFrame.
  Qed.

  (* The new indicator and the previous context can be aliases.
     Throughout this callback the receiver's temporary count is
     framed, so it must still be one at the end. Both decrements
     target a different, provably shared object. *)
  Lemma wp_finalize_shared_child tls thread client e x rs :
    x ≠ src -> live (graph (Some x)) x -> x ∈ rs ->
    protected_clear_entries tls client e -∗ indicator tls thread (Some x) -∗
    context_slot site tab (Some x) -∗ rest (Some x) rs -∗
    WP call_ptr client self {{ _, indicator tls thread (Some x) ∗ cleared ∗ rest None rs }}.
  Proof.
    iIntros (Hne Hlive Hx) "Hfn Hthread Hslot Hrest".
    iDestruct "Hslot" as (v Hv) "Hcell".
    have Hnz : address tab x ≠ NULL_loc by intros Heq; apply (nonnull tab x); rewrite Heq.
    change (val_to_loc v = Some (address tab x)) in Hv.
    destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last contradiction.
    iDestruct (lend_dying_context site outside (address tab) x rs Hne Hlive Hx with "Hrest")
      as (n Hn) "[Hcount Hback]".
    iPoseProof (wp_protected_shared _ _ _ _ _ _ _ _ _ Hnz Hn with "Hfn Hthread Hcell Hcount")
      as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (_) "($ & $ & Hcount)". by iApply "Hback".
  Qed.

  (* Start at the CPython deallocation bridge, with the old context
     still present and the owner count at zero. The generated client
     runs as tp_finalize itself. No callback can observe the intermediate
     graph during the two protected drops, so the registered change
     can be committed at return. *)
  Theorem wp_finalize_saved_context api e env tls thread callback fn typ flags k w t rs x :
    get w = Some x -> get t = None -> skip_finalizer flags k = false ->
    from_dealloc_entries api e -∗ finalize_entries (ff_call e) env -∗
    fntbl_entry (ff_test e) impl__Py_IsImmortal -∗
    finalizer_view self typ (Some fn) flags k -∗
    protected_clear_entries tls (fn_loc fn) callback -∗
    indicator tls thread (Some x) -∗ dormant w rs (Some x) -∗
    WP call_ptr api self {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      finalizer_view self typ (Some fn) flags (marked_link k) ∗
      indicator tls thread (Some x) ∗ dormant t rs (Some x) }}.
  Proof.
    iIntros (Hw Ht Hfirst) "Hapi Henv Htest Hview Hfn Hthread Hdying".
    iDestruct "Hdying" as "(_ & %Hnone & %Hzero & Hledger & Hslot & Hrest & Hzero)".
    have Hin : x ∈ with_indicator rs (Some x) by rewrite /with_indicator; multiset_solver.
    have Hne : x ≠ src by intros ->; contradiction.
    iAssert (⌜live (graph (Some x)) x⌝)%I as %Hlive.
    { iDestruct "Hledger" as "[(Hstore & _ & Herr) _]".
      iDestruct (root_live with "Hstore Herr") as %Hlive. by rewrite -Hw. }
    rewrite Hw in Hzero. iEval (rewrite Hw) in "Hslot". iEval (rewrite Hw) in "Hrest".
    iPoseProof (wp_finalize_mortal api e env self typ fn flags k 1
      (indicator tls thread (Some x) ∗ cleared ∗ rest None (with_indicator rs (Some x)))%I
      Hfirst ltac:(done) with "Hapi Henv Htest Hzero Hview [Hfn Hthread Hslot Hrest]") as "Hrun".
    { iIntros "Hone Hview".
      iPoseProof (wp_finalize_shared_child _ _ _ _ _ _ Hne Hlive Hin
        with "Hfn Hthread Hslot Hrest") as "Hclear".
      iApply (wp_wand with "Hclear"). iIntros (_) "$". by iFrame. }
    iApply wp_fupd. iApply (wp_wand with "Hrun").
    iIntros (v) "(Hv & Hzero & Hview & Hthread & Hcell & Hrest)".
    iMod (clear_ledger _ _ _ _ _ Hw Ht with "Hledger") as "Hledger". iModIntro.
    iFrame "Hv Hview Hthread". rewrite /context_dying Ht.
    iSplit; first by iPureIntro; exists (ContextEdge.record site None); apply present.
    iSplit; first done. iSplit.
    { iPureIntro. by rewrite -(context_other site outside x src) //; congruence. }
    iFrame "Hledger Hrest Hzero".
    iExists (val_of_loc NULL_loc). iFrame. by iPureIntro; apply val_to_of_loc.
  Qed.
End Finalize.
