From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Binary Indexed Forward Reference StringMutation.
From SnakeEyes.CPython Require Import BytesConcatFrame BytesConcatMissing
  ReleaseCode Release AppendDelBody.
From SnakeEyes.Examples.StringMutation Require Import Code.

Section Null.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Theorem wp_client_concat_missing client api e pv q left right w err :
    left = None ∨ right = None ->
    fntbl_entry client (impl_client_concat api) -∗ fntbl_entry api (bc_body e) -∗
    bc_release model runtime owned e -∗
    strong_slot owned pv left -∗ live_argument receiver q right -∗ runtime w err -∗
    WP call_pair client pv q {{ _, live_argument receiver q right ∗
      ∃ after, ⌜append model (max_int ssize_t) ByteSequence Keep left right w err None err after⌝ ∗
      strong_slot owned pv None ∗ runtime after err }}.
  Proof.
    iIntros (Hcase) "Hclient Hfn Hrelease Hp Hq Hw".
    iAssert (⌜left = None ∨ q = NULL_loc⌝)%I as %Hmissing.
    { destruct Hcase as [-> | ->]; first by auto. iDestruct "Hq" as %->. by auto. }
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iPoseProof (wp_bc_missing _ _ _ _ _ _ _ _ _ _ Hmissing with "Hfn Hrelease Hp Hw") as "Hdo".
    iApply (wp_wand with "Hdo"). iIntros (v) "(%after & %Hdrop & Hp & Hw)".
    iFrame "Hq". iExists after. iFrame. iPureIntro. exists after.
    destruct left, right; simpl in *; naive_solver.
  Qed.

  (* ConcatAndDel runs the nullable decrement even when the first
     guard returned immediately. No global spec for PyBytes_Concat
     and no buffer callbacks are needed for either missing operand. *)
  Theorem wp_client_concat_del_missing client wrapper api xdec e pv q left right w err :
    left = None ∨ right = None ->
    fntbl_entry client (impl_client_concat_del wrapper) -∗
    fntbl_entry wrapper (append_del_body ByteSequence api xdec) -∗
    fntbl_entry api (bc_body e) -∗ fntbl_entry xdec (impl_Py_XDECREF (bc_dec e)) -∗
    bc_release model runtime owned e -∗
    strong_slot owned pv left -∗ optional_ref owned right (val_of_loc q) -∗ runtime w err -∗
    WP call_pair client pv q {{ _, ∃ after,
      ⌜append model (max_int ssize_t) ByteSequence Consume left right w err None err after⌝ ∗
      strong_slot owned pv None ∗ runtime after err }}.
  Proof.
    iIntros (Hcase) "Hclient Hwrapper Hfn Hxdec (%dealloc & %check & #Hdec & #Htest & #Hcounts) Hp Hq Hw".
    iAssert (⌜left = None ∨ q = NULL_loc⌝)%I as %Hmissing.
    { destruct Hcase as [-> | ->]; first by auto. iDestruct "Hq" as %Hv.
      rewrite val_to_of_loc in Hv. injection Hv as ->. by auto. }
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client wrapper
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_append_del_body with "Hwrapper").
    iPoseProof (wp_bc_missing model runtime owned api e pv q left w err Hmissing
      with "Hfn [] Hp Hw") as "Hdo".
    { iExists dealloc, check. by iFrame "#". }
    iApply (wp_wand with "Hdo"). iIntros (v) "(%mid & %Hleft & Hp & Hw)".
    iPoseProof (wp_Py_XDECREF with "Hxdec Hdec Htest Hcounts") as "#Hrun".
    iApply (wp_wand with "(Hrun Hq Hw)"). iIntros (r) "(%after & %Hright & Hw)".
    iExists after. iFrame. iPureIntro. exists mid.
    destruct left, right; simpl in *; naive_solver.
  Qed.
End Null.
