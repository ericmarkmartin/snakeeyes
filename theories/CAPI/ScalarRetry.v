From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception RetryOnce.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Binding Stack Unary Exception Indicator OptionalObject.
Require SnakeEyes.Iris.ScalarRetry.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* A discarded scalar cannot be tested for failure. The branch observes
   PyErr_Occurred and reuses its receiver only after PyErr_Clear. *)
Definition blocks (api clear occurred a : loc) : gmap label stmt :=
  let call := Call (Val api) [@{expr} (use{PtrOp} (Val a))%E] in
  let probe := Call (Val occurred) [] in
  (<["#0" := expr: call ;
       if{PtrOp, Some "#1"}: probe then Goto "#2" else Goto "#3"
   ]> $ <["#1" := Return probe
   ]> $ <["#2" := expr: (Call (Val clear) []) ; expr: call ; Goto "#1"
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition retries arg fn api clear occurred :=
  f_args fn = [(arg, void*)] /\ f_local_vars fn = [] /\
  f_init fn = "#0" /\
  ∀ a, pointer_blocks fn arg a = blocks api clear occurred a.

Section Body.
  Context `{!refinedcG Σ}.
  Variable api clear occurred q : loc.
  Variable Φ : val -> iProp Σ.

  Definition steps : iProp Σ :=
    (WP call_ptr api q {{ _,
       WP Call (Val occurred) [] {{ z,
         ∃ h, ⌜val_to_loc z = Some h⌝ ∗ wp_if_precond h ∗
           ((⌜h = NULL_loc⌝ ∗ WP Call (Val occurred) [] {{ Φ }}) ∨
            (⌜h.2 ≠ 0⌝ ∗ WP Call (Val clear) [] {{ _,
              WP call_ptr api q {{ _, WP Call (Val occurred) [] {{ Φ }} }} }})) }} }})%I.

  Lemma wp_steps arg fn client :
    retries arg fn api clear occurred ->
    fntbl_entry client fn -∗ steps -∗ WP call_ptr client q {{ Φ }}.
  Proof.
    iIntros ((Ha & Hlocals & Hinit & Hbody)) "Hfn H".
    iApply (wp_pointer_blocks arg fn client q Φ Ha Hlocals Hinit with "Hfn").
    iIntros (a Hl) "Ha". rewrite (Hbody a) /blocks.
    iApply wps_goto. { reflexivity. } iNext. wps_bind.
    iApply (wp_call_pointer api a q _ Hl with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (v0) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "H"). iIntros (z) "H".
    iDestruct "H" as (h Hz) "[Htest H]".
    iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[-> H]|[%Hnz H]]".
    - rewrite bool_decide_false; last by intros Hbad; apply Hbad.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext. wps_bind.
      iApply (wp_wand with "H"). iIntros (r) "Hr".
      iApply wps_return. iFrame "Hr". by iApply (forget_pointer with "Ha").
    - rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { reflexivity. } iNext. wps_bind.
      iApply (wp_wand with "H"). iIntros (v1) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_call_pointer api a q _ Hl with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (v) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_goto. { reflexivity. } iNext. wps_bind.
      iApply (wp_wand with "H"). iIntros (r) "Hr".
      iApply wps_return. iFrame "Hr". by iApply (forget_pointer with "Ha").
  Qed.
End Body.

Section Contract.
  Context `{!refinedcG Σ} {W O E D : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable action : O -> effect W D E.
  Variable dismiss : E -> W -> W -> Prop.

  Definition post q x w v : iProp Σ :=
    (receiver q x ∗ ∃ out after, ⌜retry_once (action x) dismiss w out after⌝ ∗
      ⌜indicator_value exception_type after (pending out) v⌝ ∗
      runtime after (pending out))%I.

  Lemma post_equiv q x w v :
    Iris.ScalarRetry.post runtime receiver exception_type pointer_value action dismiss q x w v
    ⊣⊢ post q x w v.
  Proof.
    rewrite /Iris.ScalarRetry.post /post.
    iSplit; iIntros "[$ H]"; iDestruct "H" as (out after) "[Ha H]";
      iExists out,after; iFrame "Ha"; by destruct out.
  Qed.

  (* Project away the two opaque values and consume the C pointer
     test at the conditional. The logical program uses the same probe
     for both the branch and the final return. *)
  Lemma to_steps (encodes : val -> api_result D E -> Prop)
      api clear occurred q (Φ : val -> iProp Σ) :
    run (Iris.ScalarRetry.retry_probe (caesium_binding (call_ptr api) encodes)
      (clear_entry clear) (probe_entry occurred) pointer_test) q Φ -∗
    steps api clear occurred q Φ.
  Proof.
    iIntros "H". iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out _) "H". iApply (wp_wand with "H").
    iIntros (z) "[[Ht H]|[Ht H]]"; iDestruct "Ht" as (h [Hz Hh]) "Ht";
      iExists h; iFrame "Ht"; iSplit; first done.
    - by iLeft; iFrame.
    - done.
    - iRight. iSplit; first done.
      iApply (wp_wand with "H"). iIntros (u) "H".
      iApply (wp_wand with "H"). iIntros (v') "H".
      by iDestruct "H" as (out' _) "H".
  Qed.

  (* No assumption about injectivity or even a distinguished error
     sentinel. Only the indicator and receiver loan are used. *)
  Lemma wp_retry (encodes : val -> api_result D E -> Prop) arg fn client
      api clear occurred q x w :
    retries arg fn api clear occurred ->
    fntbl_entry client fn -∗
    unary_spec runtime receiver action (caesium_binding (call_ptr api) encodes) -∗
    occurred_spec runtime exception_type occurred -∗ test_indicator runtime exception_type -∗
    clear_spec runtime dismiss clear -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x w }}.
  Proof.
    iIntros (Hshape) "Hfn #Hapi #Hoccurred #Htest Hclear Hx Hw".
    iApply (wp_steps api clear occurred q _ arg fn client Hshape with "Hfn").
    iApply (to_steps encodes api clear occurred q).
    iAssert (occurred_spec runtime exception_type occurred) as "Hprobe"; first done.
    iPoseProof (test_occurred runtime exception_type occurred with "Hoccurred Htest") as "Hflag".
    iEval (rewrite occurred_spec_equiv) in "Hprobe".
    iEval (rewrite clear_spec_equiv) in "Hclear".
    iPoseProof (Iris.ScalarRetry.run_retry_probe (caesium_binding (call_ptr api) encodes)
      (clear_entry clear) (probe_entry occurred) pointer_test runtime receiver
      exception_type pointer_value action dismiss q x w
      with "Hapi Hflag Hprobe Hclear Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "Hv". by rewrite -post_equiv.
  Qed.
End Contract.
