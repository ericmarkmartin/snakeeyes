From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Reference Exception Ssize GC.
From SnakeEyes.Examples.GC Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode ExceptionCode Raised
  GCControlCode GCControlState GCControl GCCollectFrame GCCollectCall.

Local Open Scope Z_scope.

Section Driver.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable e : control_env.
  Variable d : collect_env.
  Variable t interp : loc.
  Variable rest : bool -> W -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.
  Variable run_cycle : cycle W.

  Definition cycle_heap busy w err : iProp Σ := (rest busy w ∗ pending_ref owned t err)%I.
  Local Notation runtime := (gc_runtime e t interp cycle_heap).

  Lemma cycle_pending : ⊢ pending_access runtime owned t.
  Proof.
    iIntros "!>" (s err) "(Hctx & Hcell & Hw & Hpending)".
    iFrame "Hpending". iIntros (fresh) "Hpending". by iFrame.
  Qed.

  Definition saved_indicator_entries xdec dec : iProp Σ :=
    (fntbl_entry (save_error d) impl__PyErr_GetRaisedException ∗
     fntbl_entry (restore_error d) (impl__PyErr_SetRaisedException xdec) ∗
     fntbl_entry xdec (impl_Py_XDECREF dec))%I.

  (* gc_collect_main runs with an empty indicator. Its guard rejects a
     recursive request, and its callbacks may change the enabled flag. *)
  Definition driver_result (busy : bool) w v : iProp Σ :=
    if busy then (⌜index_value v 0⌝ ∗ runtime (GCState true true w) None)%I
    else (∃ reclaimed uncollectable on after,
      ⌜run_cycle (GCState true true w) reclaimed uncollectable (GCState on true after)⌝ ∗
      ⌜index_value v (Z.of_nat (reclaimed + uncollectable))⌝ ∗
      runtime (GCState on false after) None)%I.

  Definition driver : iProp Σ :=
    (□ ∀ busy w generation reason, ⌜val_to_Z generation i32 = Some 2⌝ -∗
      ⌜val_to_Z reason u32 = Some 2⌝ -∗ runtime (GCState true busy w) None -∗
      WP Call (Val (collect_main d)) [Val t;Val generation;Val reason]
        {{ driver_result busy w }})%I.

  Lemma driver_transition busy w v :
    driver_result busy w v -∗
    ∃ n after, ⌜index_value v n⌝ ∗ ⌜collect run_cycle (GCState true busy w) n after⌝ ∗
      runtime after None.
  Proof.
    destruct busy.
    - iIntros "[%Hv Hw]". iExists 0, (GCState true true w). by iFrame.
    - iIntros "H". iDestruct "H" as (m k on after Hcycle Hv) "Hw".
      iExists (Z.of_nat (m + k)), (GCState on false after). iFrame. iSplit; first done.
      iPureIntro. by exists m, k, on, after.
  Qed.

  Lemma wp_collect_active xdec dec busy w err :
    saved_indicator_entries xdec dec -∗ driver -∗ runtime (GCState true busy w) err -∗
    collect_branch e d t true (λ v,
      ∃ n, ⌜index_value v n⌝ ∗ ∃ after,
        ⌜collect run_cycle (GCState true busy w) n after⌝ ∗ runtime after err)%I.
  Proof.
    iIntros "(Hsave & Hinstall & Hxdec) #Hdriver Hw".
    iPoseProof cycle_pending as "#Hpending".
    iApply wps_collect_enabled.
    iPoseProof (wp__PyErr_GetRaisedException with "Hsave Hpending Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (x) "[Hsaved Hw]".
    iSplit.
    { by iApply (exception_location with "Hsaved"). }
    iIntros (generation reason Hg Hr).
    iPoseProof ("Hdriver" $! busy w generation reason with "[] [] Hw") as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (v) "Hresult".
    iDestruct (driver_transition with "Hresult") as (n after Hv Hcollect) "Hw".
    iSplit; first by iPureIntro; exists n.
    iApply (wp_replace_pending with "Hinstall Hpending Hsaved Hw"). iIntros (u Hu) "Hw".
    iApply (wp_nullable_reference _ _ _ _ _ Hu with "Hxdec []"); first iApply wp_if_precond_null.
    rewrite decide_True; last done. iExists n. iSplit; first done. by iExists after; iFrame.
  Qed.

  Theorem wp_PyGC_Collect api xdec dec :
    fntbl_entry api (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    saved_indicator_entries xdec dec -∗ driver -∗ collect_api runtime run_cycle api.
  Proof.
    iIntros "#Hfn #Hthread #Hindicator #Hdriver !>" (s err) "(Hctx & Hcell & Hw)".
    destruct s as [on busy w].
    iApply (wp_collect_guard with "Hfn Hthread Hctx Hcell"). iIntros "Hctx Hcell".
    destruct on.
    - by iApply (wp_collect_active with "Hindicator Hdriver [$Hctx $Hcell $Hw]").
    - iExists 0. iSplit; first done. iExists (GCState false busy w). by iFrame.
  Qed.

  Theorem wp_collect_client client api xdec dec :
    fntbl_entry client (impl_client_collect api) -∗ fntbl_entry api (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    saved_indicator_entries xdec dec -∗ driver -∗ collect_api runtime run_cycle client.
  Proof.
    iIntros "Hclient Hfn Hthread Hind Hdriver". iApply (wp_collect with "Hclient").
    by iApply (wp_PyGC_Collect with "Hfn Hthread Hind Hdriver").
  Qed.
End Driver.

Section Disabled.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable e : control_env.
  Variable t interp : loc.
  Variable rest : bool -> W -> option E -> iProp Σ.
  Local Notation runtime := (gc_runtime e t interp rest).

  (* No driver or exception handling code is needed on this path. *)
  Theorem wp_collect_disabled d api busy w err :
    fntbl_entry api (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    runtime (GCState false busy w) err -∗
    WP Call (Val api) [] {{ v, ⌜index_value v 0⌝ ∗ runtime (GCState false busy w) err }}.
  Proof.
    iIntros "Hfn Hthread (Hctx & Hcell & Hw)".
    iApply (wp_collect_guard with "Hfn Hthread Hctx Hcell"). iIntros "Hctx Hcell".
    by iFrame.
  Qed.
End Disabled.
