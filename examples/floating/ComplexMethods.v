From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Methods CheckedMethod
  Floating ResultCheck ComplexMethods ComplexAccess ComplexTrace.
From SnakeEyes.CAPI Require Import Unary Floating.
From SnakeEyes.CAPI Require Import ComplexMethods.
From SnakeEyes.Examples.Floating Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ, Countable Id} {W Slot E D : Type}.
  Variable p : complex_methods W Id Slot E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable decode : val -> option D.
  Local Notation fp := (numbers p).
  Local Notation contract := (access_spec p runtime receiver decode).
  Local Notation native := (complex_payload fp).

  Theorem wp_component imag client api :
    fntbl_entry client (extractor (part imag) api) -∗ contract imag api -∗ contract imag client.
  Proof.
    rewrite !access_spec_equiv.
    exact (wp_extract (installed p) runtime receiver decode (part imag) client api).
  Qed.

  Theorem wp_access imag client api q x w out after :
    effect_at (access p imag x) w out after ->
    fntbl_entry client (extractor (part imag) api) -∗ contract imag api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q {{ v, receiver q x ∗
      ⌜represents decode v (encode_result id (minus_one fp) out).1⌝ ∗
      runtime after (pending out) }}.
  Proof.
    iIntros (Hstep) "Hfn Hapi Hx Hw".
    iApply (wp_access_known p runtime receiver decode imag client q x w out after Hstep
      with "[Hfn Hapi] Hx Hw").
    by iApply (wp_component with "Hfn Hapi").
  Qed.

  Corollary wp_native imag client api q x w z :
    native w x = Some z ->
    fntbl_entry client (extractor (part imag) api) -∗ contract imag api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q {{ v, receiver q x ∗
      ⌜represents decode v (component imag z)⌝ ∗ runtime w None }}.
  Proof.
    intros Hp. exact (wp_access imag client api q x w (Returned (component imag z)) w
      (direct p imag x w z Hp)).
  Qed.

  (* A missing __complex__ still requires a successful float conversion
     before the imaginary part can be reported as positive zero. *)
  Theorem wp_imaginary_zero client api q x w d after :
    native w x = None -> Runtime.ComplexMethods.lookup p w x = None ->
    effect_at (as_double fp x) w (Returned d) after ->
    fntbl_entry client (impl_client_imag api) -∗ contract true api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q {{ v, receiver q x ∗
      ⌜represents decode v (positive_zero fp)⌝ ∗ runtime after None }}.
  Proof.
    intros Hp Hmiss Hfloat.
    exact (wp_access true client api q x w (Returned (positive_zero fp)) after
      (fallback_value p true x w d after Hp Hmiss Hfloat)).
  Qed.

  Theorem wp_imaginary_failure client api q x w e after :
    native w x = None -> Runtime.ComplexMethods.lookup p w x = None ->
    effect_at (as_double fp x) w (Raised e) after ->
    fntbl_entry client (impl_client_imag api) -∗ contract true api -∗
    receiver q x -∗ runtime w None -∗ WP call_ptr client q {{ v, receiver q x ∗
      ⌜represents decode v (minus_one fp)⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros Hp Hmiss Hfloat.
    exact (wp_access true client api q x w (Raised e) after
      (fallback_error p true x w e after Hp Hmiss Hfloat)).
  Qed.

  (* The second projection gets a new lookup in the world left by
     the first one. It need not come from the same pair. *)
  Theorem wp_separate_reads real imag get_real get_imag q x w first mid next after :
    effect_at (parts p x) w (Returned first) mid ->
    effect_at (parts p x) mid next after ->
    fntbl_entry real (impl_client_real get_real) -∗ contract false get_real -∗
    fntbl_entry imag (impl_client_imag get_imag) -∗ contract true get_imag -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr real q {{ r, WP call_ptr imag q {{ i, receiver q x ∗
      ⌜represents decode r first.1⌝ ∗
      ⌜represents decode i (encode_result snd (minus_one fp) next).1⌝ ∗
      runtime after (pending next) }} }}.
  Proof.
    iIntros (Hfirst Hnext) "Hr Hreal Hi Himag Hx Hw".
    iPoseProof (wp_access false real get_real q x w _ mid (chosen p false _ _ _ _ Hfirst)
      with "Hr Hreal Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(Hx & %Hvalue & Hw)".
    iPoseProof (wp_access true imag get_imag q x mid _ after (chosen p true _ _ _ _ Hnext)
      with "Hi Himag Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (i) "(Hx & %Hi & Hw)".
    destruct next; by iFrame.
  Qed.
End Clients.
