From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Recursion.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary CString Recursion.
From SnakeEyes.CPython Require Import RecursionOverflow RecursionState RecursionAPI.
From SnakeEyes.Examples.Recursion Require Import Code Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ, !ghost_mapG Σ Z unit} {W E : Type}.
  Variable γ : gname.
  Variable tls t : loc.
  Variable base : Z -> nat -> W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable e : recursion_symbols.
  Variable get enter entry leave exit : loc.
  Local Notation state := (recursion_state γ tls t base).
  Local Notation token := (recursion_permit γ).

  Lemma wp_cpython_enter client :
    fntbl_entry client (impl_client_enter enter) -∗ enter_code tls e get enter entry -∗
    overflow_report tls t base overflow e -∗ enter_api state overflow token client.
  Proof.
    iIntros "Hclient Hcode Hreport". iApply (wp_enter with "Hclient").
    by iApply (wp_Py_EnterRecursiveCall with "Hcode Hreport").
  Qed.

  Lemma wp_cpython_leave client :
    fntbl_entry client (impl_client_leave leave) -∗ leave_code tls e get leave exit -∗
    leave_api state token client.
  Proof.
    iIntros "Hclient Hcode". iApply (wp_leave with "Hclient").
    by iApply (wp_Py_LeaveRecursiveCall with "Hcode").
  Qed.

  Definition guard_code client : iProp Σ :=
    (fntbl_entry client (impl_client_call_guard enter leave) ∗
     enter_code tls e get enter entry ∗ leave_code tls e get leave exit)%I.

  Theorem wp_cpython_call_guard client p q bytes s :
    location_string bytes -> guard_code client -∗ overflow_report tls t base overflow e -∗
    cstring_fraction p q bytes -∗ state s None -∗
    WP call_ptr client p {{ guard_post state overflow p q bytes s }}.
  Proof.
    iIntros (Hloc) "(Hclient & Henter & Hleave) Hreport Hp Hs".
    iApply (wp_call_guard state overflow token _ _ _ _ _ _ _ Hloc
      with "Hclient [Henter Hreport] [Hleave] Hp Hs").
    - by iApply (wp_Py_EnterRecursiveCall with "Henter Hreport").
    - by iApply (wp_Py_LeaveRecursiveCall with "Hleave").
  Qed.

  (* Even the first overflowing attempt leaves the C counter exactly
     where the caller left it. There is no matching leave on this path. *)
  Theorem wp_cpython_guard_exhausted client p q bytes s :
    location_string bytes -> c_left s = -1 ->
    guard_code client -∗ overflow_report tls t base overflow e -∗
    cstring_fraction p q bytes -∗ state s None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗ cstring_fraction p q bytes ∗
      ∃ err after, ⌜overflow bytes (call_data s) err after⌝ ∗
        state (CallState (py_limit s) (py_depth s) (-1) after) (Some err) }}.
  Proof.
    iIntros (Hloc Hn) "Hcode Hreport Hp Hs".
    iPoseProof (wp_cpython_call_guard _ _ _ _ _ Hloc with "Hcode Hreport Hp Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep Hv) "Hs".
    destruct Hstep as [mid [Henter Hafter]].
    rewrite /enter_call Hn in Henter.
    destruct Henter as (err & w & Hfail & -> & ->). subst after.
    iSplit; first done. iExists err, w. by iFrame.
  Qed.
End Clients.
