From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Audit.
From SnakeEyes.Iris Require Import Contract Bind Effects Methods OperatorPhase LengthConversion
  RootedCleanup AuditNative AuditPython AuditPhase.

(* Global hooks accept the original event bytes. Only an interpreter
   listener requires decoding. Both the probe and the interpreter
   check see the world left by the native callbacks. *)
Section Dispatch.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold cursor access : O -> iProp Σ.
  Variable event : text.
  Variable bytes : iProp Σ.
  Local Notation status := (api_result unit E).
  Local Notation result := (api_result O E).
  Local Notation decode_event := (decode_call (codec_ops m) UTF8 None event).
  Variable globals : binding Σ O status.
  Variable record_event : binding Σ O unit.
  Variable query : program Σ (option O).
  Variable decode : program Σ result.
  Variable open_it : binding Σ O result.
  Variable loop : binding Σ (O * O * O) status.
  Variable drop : binding Σ O unit.
  Local Notation release_spec := (drop_value_spec runtime hold (release m) drop).
  Local Notation visit_spec := (AuditPython.spec m runtime hold cursor loop).

  Definition probe_spec :=
    (□ ∀ args w, bytes -∗ hold args -∗ runtime w None -∗
      run record_event args (λ _, ∃ after, ⌜probe m event args w after⌝ ∗
        bytes ∗ hold args ∗ runtime after None))%I.
  Definition query_spec :=
    (□ ∀ w, runtime w None -∗ run query tt (λ hooks,
      ⌜hooks = python_hooks m w⌝ ∗ accepted_ref access hooks ∗ runtime w None))%I.
  Definition decode_spec :=
    (□ ∀ w, bytes -∗ runtime w None -∗
      run_effect runtime decode tt decode_event w (λ out _, bytes ∗ success_refs hold out))%I.
  Definition open_spec :=
    (□ ∀ hooks w, access hooks -∗ runtime w None -∗
      run_effect runtime open_it hooks (iterator m hooks) w
        (λ out _, success_refs (λ it, hold it ∗ cursor it) out))%I.

  Definition visit name args : binding Σ O status :=
    dispatch (λ it, Bind.invoke loop (name,args,it) finish).
  Definition process args hooks : binding Σ O status :=
    dispatch (λ name, Bind.invoke
      (chain_binding open_it (cleanup_binding (visit name args) drop)) hooks finish).
  Definition enter args hooks :=
    chain_binding decode (cleanup_binding (process args hooks) drop).
  Definition current : binding Σ O status :=
    dispatch (λ args, Bind.invoke query tt (λ hooks, match hooks with
      | None => finish (Returned tt)
      | Some h => enter args h
      end)).

  Lemma run_iterator args hooks name w :
    open_spec -∗ visit_spec -∗ release_spec -∗
    hold name -∗ hold args -∗ access hooks -∗ runtime w None -∗
    run_effect runtime (process args hooks) name
      (chain (iterator m hooks) (λ it, cleanup (release m) it (traced m name args it))) w
      (λ _ _, hold name ∗ hold args).
  Proof.
    iIntros "#Hopen #Hloop #Hdrop Hn Ha Haccess Hw".
    iPoseProof (run_effect_frame runtime _ _ _ _ _ (hold name ∗ hold args)%I
      with "[$Hn $Ha] (Hopen Haccess Hw)") as "H".
    iApply (run_then_drop with "Hdrop H").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (it mid _) "[[Hn Ha] [Hi Hc]] Hw".
      iPoseProof ("Hloop" $! name args it mid with "[$Hn $Ha $Hi $Hc] Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (final Hrun) "[(Hn & Ha & Hi & _) Hw]".
      iExists final. by iFrame.
  Qed.

  Lemma run_current args w :
    query_spec -∗ decode_spec -∗ open_spec -∗ visit_spec -∗ release_spec -∗
    bytes -∗ hold args -∗ runtime w None -∗
    run_effect runtime current args (interpreted m event args) w
      (λ _ _, bytes ∗ hold args).
  Proof.
    iIntros "#Hquery #Hdecode #Hopen #Hloop #Hdrop Hname Ha Hw".
    iApply (run_wand with "(Hquery Hw)"). iIntros (found) "(-> & Hfound & Hw)".
    rewrite /interpreted. destruct (python_hooks m w) as [hooks|]; last by iExists w; iFrame.
    iPoseProof (run_effect_frame runtime _ _ _ _ _ (hold args ∗ access hooks)%I
      with "[$Ha $Hfound] (Hdecode Hname Hw)") as "H".
    iApply (run_then_drop with "Hdrop H").
    - by iIntros (e mid _) "[[$ _] [$ _]]".
    - iIntros (name mid _) "[[Ha Haccess] [Hname Hn]] Hw".
      iPoseProof (run_iterator args hooks name mid with "Hopen Hloop Hdrop Hn Ha Haccess Hw") as "H".
      iApply (run_effect_wand with "H"). iIntros (out final _) "[Hn Ha]". by iFrame.
  Qed.

  Definition interpreter (tracing : bool) args : binding Σ unit status :=
    if tracing then Bind.invoke record_event args (λ _, Bind.invoke current args finish)
    else Bind.invoke current args finish.
  Definition send tracing : binding Σ O status :=
    dispatch (λ args, Bind.invoke (chain_binding globals (interpreter tracing args)) args finish).

  Theorem install :
    AuditNative.spec m runtime hold event bytes globals -∗ probe_spec -∗ query_spec -∗
    decode_spec -∗ open_spec -∗ visit_spec -∗ release_spec -∗
    send_spec m runtime hold send event bytes.
  Proof.
    iIntros "#Hglobal #Hprobe #Hquery #Hdecode #Hopen #Hloop #Hdrop !>"
      (tracing args w) "Hname Ha Hw".
    iApply (run_chain with "(Hglobal Hname Ha Hw)").
    - by iIntros (e mid _) "H".
    - iIntros ([] mid _) "[Hname Ha] Hw". destruct tracing.
      + iApply (run_wand with "(Hprobe Hname Ha Hw)"). iIntros (_) "H".
        iDestruct "H" as (start Hprobe) "(Hname & Ha & Hw)".
        iPoseProof (run_current args start with "Hquery Hdecode Hopen Hloop Hdrop Hname Ha Hw") as "H".
        iApply (run_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (final Hinterpreted) "[Hr Hw]". iExists final.
        iFrame. iPureIntro. by exists start.
      + by iApply (run_current args mid with "Hquery Hdecode Hopen Hloop Hdrop Hname Ha Hw").
  Qed.
End Dispatch.
