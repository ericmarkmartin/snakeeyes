From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Traceback TracePrinting.
From SnakeEyes.Iris Require Import Contract Traceback.
From SnakeEyes.CAPI Require Import Unary Binary Reference Exception Status Binding.

Section Frames.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : trace_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.

  Definition code_api (api : loc) :=
    code_spec model runtime receiver (optional_ref owned)
      (projected_binding (call_ptr api) id).

  Definition line_api (api : loc) :=
    line_spec model runtime receiver
      (caesium_binding (call_ptr api) (λ v n, val_to_Z v i32 = Some n)).

  Definition here_api (api : loc) :=
    here_spec model runtime receiver (int_binding status_code (call_ptr api)).

  Definition capture :=
    captured model runtime receiver (exception_reference exception_ref).

  Lemma wp_capture_start api take p f info w original :
    frame_at model w f = Some info ->
    here_api api -∗ get_raised_spec runtime exception_ref take -∗
    receiver p f -∗ runtime w (Some original) -∗
    WP call_ptr api p {{ _, WP Call (Val take) [] {{ capture p f info w original }} }}.
  Proof.
    iIntros (Hframe) "Hapi Htake Hp Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_capture model runtime receiver
      (Iris.Reference.optional_owned pointer_value exception_ref)
      (int_binding status_code (call_ptr api))
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      p f info w original Hframe with "Hapi Htake Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (out) "[_ $]".
  Qed.
End Frames.

Section Print.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : print_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition printer (api : loc) : binding Σ (loc * loc) (api_result unit E) :=
    int_binding status_code (λ p : loc * loc, call_pair api p.1 p.2).

  Definition print_api api :=
    print_spec model (max_int i64) runtime receiver (live_argument receiver) (printer api).

  Lemma wp_empty api q w :
    print_api api -∗ runtime w None -∗
    WP call_pair api NULL_loc q {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime w None }}.
  Proof.
    iIntros "[_ #Hapi] Hw".
    iPoseProof ("Hapi" $! NULL_loc q w with "[] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & _ & $)". done.
  Qed.

  Lemma wp_disabled api p q tb file w n :
    printable model w (Some tb) file -> n <= 0 ->
    (forall result mid, get_limit model w result mid ->
        result = Returned (Some n) /\ mid = w) ->
    print_api api -∗ live_argument receiver p (Some tb) -∗ receiver q file -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      live_argument receiver p (Some tb) ∗ receiver q file ∗ runtime w None }}.
  Proof.
    iIntros (Hsafe Hn Hlimit) "Hapi Hp Hq Hw".
    iPoseProof (run_disabled model (max_int i64) runtime receiver (live_argument receiver)
      (printer api) p q tb file w n Hsafe Hn Hlimit with "Hapi Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & $ & $ & $)". done.
  Qed.
End Print.
