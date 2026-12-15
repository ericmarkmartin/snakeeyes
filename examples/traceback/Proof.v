From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Traceback TracePrinting.
From SnakeEyes.CAPI Require Import Unary Binary Reference Exception Traceback.
From SnakeEyes.Examples.Traceback Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : trace_model W O E.
  Variable printing : print_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.

  Lemma wp_code client api :
    fntbl_entry client (impl_client_code api) -∗
    code_api model runtime receiver owned api -∗ code_api model runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p f info w err Hframe) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" $! p f info w err with "[//] Hp Hw").
  Qed.

  Lemma wp_line client api :
    fntbl_entry client (impl_client_line api) -∗
    line_api model runtime receiver api -∗ line_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p f info w err Hframe) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" $! p f info w err with "[//] Hp Hw").
  Qed.

  Lemma wp_here client api :
    fntbl_entry client (impl_client_here api) -∗
    here_api model runtime receiver api -∗ here_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p f info w original Hframe) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" $! p f info w original with "[//] Hp Hw").
  Qed.

  Lemma wp_print client api :
    fntbl_entry client (impl_client_print api) -∗
    print_api printing runtime receiver api -∗ print_api printing runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi". iSplit.
    - iDestruct "Hapi" as "[#Hprint _]".
      iIntros "!>" (p q root file w Hsafe) "Hp Hq Hw".
      iApply (wp_forward_pair with "Hfn").
      iApply ("Hprint" with "[//] Hp Hq Hw").
    - iDestruct "Hapi" as "[_ #Hempty]". iIntros "!>" (p q w) "Hp Hw".
      iApply (wp_forward_pair with "Hfn"). iApply ("Hempty" with "Hp Hw").
  Qed.

  Corollary wp_print_empty client api q w :
    fntbl_entry client (impl_client_print api) -∗
    print_api printing runtime receiver api -∗ runtime w None -∗
    WP call_pair client NULL_loc q {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime w None }}.
  Proof.
    iIntros "Hfn Hapi Hw".
    iPoseProof (wp_print with "Hfn Hapi") as "H".
    iApply (wp_empty with "H Hw").
  Qed.

  Lemma wp_capture client api take p f info w original :
    frame_at model w f = Some info ->
    fntbl_entry client (impl_client_capture take api) -∗
    here_api model runtime receiver api -∗ get_raised_spec runtime exception_ref take -∗
    receiver p f -∗ runtime w (Some original) -∗
    WP call_ptr client p {{ capture model runtime receiver exception_ref p f info w original }}.
  Proof.
    iIntros (Hframe) "Hfn Hapi Htake Hp Hw".
    iPoseProof (wp_capture_start model runtime receiver exception_ref api take
      p f info w original Hframe with "Hapi Htake Hp Hw") as "Hcall".
    iApply (wp_after_unary with "Hfn Hcall"). by iIntros (v) "H".
  Qed.

  Corollary wp_capture_attached client api take p f info w original :
    frame_at model w f = Some info ->
    (forall e mid, ~ allocate model (Runtime.Traceback.head model f info original w) w (Raised e) mid) ->
    fntbl_entry client (impl_client_capture take api) -∗
    here_api model runtime receiver api -∗ get_raised_spec runtime exception_ref take -∗
    receiver p f -∗ runtime w (Some original) -∗
    WP call_ptr client p {{ v, receiver p f ∗ exception_reference exception_ref (Some original) v ∗
      ∃ after, ⌜prepended model f info original w after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hframe Halloc) "Hfn Hapi Htake Hp Hw".
    iPoseProof (wp_capture client api take p f info w original Hframe
      with "Hfn Hapi Htake Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after [Hhere Hpost]) "[Href Hw]".
    destruct out as [[]|e].
    - iFrame "Href". iExists after. by iFrame.
    - exfalso. destruct (chained_context _ _ _ _ _ _ _ Hhere) as [ready [committed [Hmake _]]].
      by eapply Halloc.
  Qed.
End Clients.
