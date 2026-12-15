From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral Text Codecs BuildScalar.
From SnakeEyes.CAPI Require Import Forward Reference CString BuildInput BuildScalar.
From SnakeEyes.Examples.BuildValue Require Import Code.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E X D : Type}.
  Variable spell : X -> text.
  Variable extra : D -> X -> list VaList.argument.
  Variable data : D -> X -> iProp Σ.
  Variable action : X -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation contract := (va_api spell extra data action runtime owned project).

  Theorem wp_copy client api :
    fntbl_entry client (impl_client_vbuild api) -∗ contract api -∗ contract client.
  Proof.
    refine (wp_forward_cursor spell extra data action runtime owned project "receiver" "values"
      client api _). check_forwarder.
  Qed.

  Variable im : integral_model W O E.
  Variable cm : codec_model W O E.

  Theorem wp_copy_scalar client api f p a n w :
    fntbl_entry client (impl_client_vbuild api) -∗
    scalar_va im cm runtime owned project api -∗
    cstring_fraction f.1 f.2 (spelling a) -∗ VaList.active project p [actual a n] -∗
    runtime w None -∗ WP cursor_call client (f,p) {{ v,
      VaList.active project p [actual a n] ∗ post im cm runtime owned f a n w v }}.
  Proof.
    iIntros "Hfn Hapi Hf Hp Hw".
    iPoseProof (wp_forward_cursor fmt args no_data (scalar im cm) runtime owned project
      "receiver" "values" client api with "Hfn Hapi") as "Hclient"; first check_forwarder.
    by iApply (wp_scalar_va im cm runtime owned project client f a p n w
      with "Hclient Hf Hp Hw").
  Qed.
End Clients.

From SnakeEyes.Runtime Require Import WideText BuildStrings.
From SnakeEyes.CAPI Require Import BuildStrings.

Section Strings.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable cm : codec_model W O E.
  Variable wm : wide_model W O E.
  Variable none : O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable project : VaList.projection Σ.

  Lemma wp_va_string client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    string_va cm wm none runtime owned project api -∗
    string_va cm wm none runtime owned project client.
  Proof.
    exact (Inputs.wp_copy spelling args storage (convert cm wm none) runtime owned project client api).
  Qed.

  (* Reusing the caller's typed cursor requires retaining both the
     pointer and the following count, even for a null source. *)
  Theorem wp_null_string client api f c k n w :
    fntbl_entry client (impl_client_vbuild api) -∗
    string_va cm wm none runtime owned project api -∗
    cstring_fraction f.1 f.2 (spelling (Input k (Some n) None)) -∗
    VaList.active project c [VaList.Ptr (pointer k) NULL_loc;VaList.Integer ssize_t n] -∗
    runtime w None -∗
    WP cursor_call client (f,c) {{ v,
      cstring_fraction f.1 f.2 (spelling (Input k (Some n) None)) ∗
      VaList.active project c [VaList.Ptr (pointer k) NULL_loc;VaList.Integer ssize_t n] ∗
      optional_ref owned (Some none) v ∗ runtime w None }}.
  Proof.
    iIntros "Hfn Hapi Hf Hc Hw".
    iPoseProof (wp_va_string with "Hfn Hapi") as "H".
    iPoseProof (BuildStrings.wp_copy cm wm none runtime owned project client f NULL_loc c
      (Input k (Some n) None) w with "H Hf Hc [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & _ & H)".
    iDestruct "H" as (out after [-> ->]) "H". done.
  Qed.
End Strings.
