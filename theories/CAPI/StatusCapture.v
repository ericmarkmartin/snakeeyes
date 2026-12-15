From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference StatusCapture.
From SnakeEyes.CAPI Require Import Binding Status Exception Stack Binary.
Local Open Scope string_scope.

Section Capture.
  Context `{!refinedcG Σ} {W E A T : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.
  Variable action : effect W T E.
  Variable returned : api_result T E -> W -> iProp Σ.

  Definition capture :=
    captured runtime (optional_owned pointer_value owned) action returned.

  Lemma wp_capture encode (call : A -> expr) arg take w :
    run_effect runtime (int_binding encode call) arg action w returned -∗
    get_raised_spec runtime owned take -∗
    WP call arg {{ _, WP Call (Val take) [] {{ capture w }} }}.
  Proof.
    iIntros "H Htake". iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_capture runtime (optional_owned pointer_value owned) action returned
      (int_binding encode call) arg (projected_binding (λ _ : unit, Call (Val take) []) id) w
      with "H Htake") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out) "[_ $]".
  Qed.
End Capture.

Definition capture_pair (api take : loc) :=
  pair_function (expr: (Call (Val api) [@{expr} use{PtrOp} ("receiver");
       use{PtrOp} ("value") ]) ; Return (Call (Val take) [@{expr} ]))%E.

Lemma wp_capture_pair `{!refinedcG Σ} client api take p q (Φ : val -> iProp Σ) :
  fntbl_entry client (capture_pair api take) -∗
  WP call_pair api p q {{ _, WP Call (Val take) [] {{ Φ }} }} -∗
  WP call_pair client p q {{ Φ }}.
Proof.
  iIntros "Hfn H". iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
  rewrite /subst_stmt /subst_l /subst /=.
  wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
  iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
  iApply (wp_wand with "H"). iIntros (v) "H".
  iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
  wps_bind. iApply (wp_wand with "H"). iIntros (z) "H".
  iApply wps_return. iFrame "H". iSplitL "Ha".
  - by iApply (forget_pointer with "Ha").
  - by iApply (forget_pointer with "Hb").
Qed.
