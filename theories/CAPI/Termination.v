From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Embedding Termination.
From SnakeEyes.Iris Require Import Contract Embedding Termination.
From SnakeEyes.CAPI Require Import Unary CString.

(* Ordinary Caesium WP has only a normal continuation. The host supplies
   an additional terminal continuation. We can transfer a postcondition
   to it and prove safety with no normal return. This does not prove
   liveness or a particular OS observation. *)
Section Termination.
  Context `{!refinedcG Σ}.
  Variable permit : terminal -> iProp Σ.

  Definition terminal_binding {A} (call : A -> expr) : binding Σ A terminal.
  Proof.
    refine {| run := λ a Φ, ((∀ event, Φ event -∗ permit event) -∗
      WP call a {{ _, False }})%I |}.
    iIntros (a Φ Ψ) "H Hmap Hhost". iApply "H".
    iIntros (event) "HΦ". iApply "Hhost". by iApply "Hmap".
  Defined.

  Definition integer (v : val) n := val_to_Z v i32 = Some n.
  Definition exit_call (api : loc) (v : val) := Call (Val api) [Val v].

  Context {W T I F : Type}.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.

  Definition exit_api api :=
    exit_spec m ops integer (terminal_binding (exit_call api)).

  Lemma wp_dormant_exit api v requested stale settings w :
    integer v requested ->
    exit_api api -∗ process m ops (Dormant stale settings) w -∗ permit (RequestExit requested) -∗
    WP exit_call api v {{ _, False }}.
  Proof.
    iIntros (Hn) "#Hapi Hstate Hpermit".
    iApply ("Hapi" $! v requested (Dormant stale settings) w with "[//] Hstate").
    iIntros (event) "H". iDestruct "H" as (next after Hexit) "_".
    apply dormant_exit in Hexit as [-> _]. done.
  Qed.

  Lemma wp_exit api v requested s w :
    integer v requested ->
    exit_api api -∗ process m ops s w -∗
    (permit (RequestExit requested) ∧ permit (RequestExit 120)) -∗
    WP exit_call api v {{ _, False }}.
  Proof.
    iIntros (Hn) "#Hapi Hstate Hpermit".
    iApply ("Hapi" $! v requested s w with "[//] Hstate").
    iIntros (event) "H". iDestruct "H" as (next after Hexit) "_".
    destruct (exit_status _ _ _ _ _ _ _ Hexit) as [->| ->].
    - by iDestruct "Hpermit" as "[Hpermit _]".
    - by iDestruct "Hpermit" as "[_ Hpermit]".
  Qed.

  Variable emergency : text -> iProp Σ.
  Definition message (p : loc * Qp) := cstring_fraction p.1 p.2.
  Definition fatal_call (api : loc) (p : loc * Qp) := call_ptr api p.1.
  Definition fatal_api api :=
    fatal_spec message emergency (terminal_binding (fatal_call api)).

  Lemma wp_fatal api p msg :
    fatal_api api -∗ message p msg -∗ emergency msg -∗ permit (RequestAbort msg) -∗
    WP fatal_call api p {{ _, False }}.
  Proof.
    iIntros "#Hapi Hmsg Hsafe Hpermit". iApply ("Hapi" with "Hmsg Hsafe").
    by iIntros (event ->).
  Qed.
End Termination.
