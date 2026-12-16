From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen ReferenceTrace
  ObjectDropCode.

Local Open Scope string_scope.

Definition dealloc_blocks rt get (a fn tr t d : loc) :=
  subst_stmt [("op", val_of_loc a); ("dealloc", val_of_loc fn); ("tracer", val_of_loc tr);
    ("type", val_of_loc t); ("data", val_of_loc d)] <$> f_code (impl__Py_Dealloc rt get).

Lemma destroy_trace_site rt get a fn tr t d :
  trace_site rt a tr d true (dealloc_blocks rt get a fn tr t d).
Proof. by constructor. Qed.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition dealloc_post a fn tr t d Q (_ : val) :=
    (a ↦|void*| ∗ fn ↦|void*| ∗ tr ↦|void*| ∗ t ↦|void*| ∗ d ↦|void*| ∗ Q)%I.

  Lemma wp_dealloc_frame api rt get p Q :
    fntbl_entry api (impl__Py_Dealloc rt get) -∗
    (∀ a fn tr t d, pointer_word a p -∗ fn ↦|void*| -∗ tr ↦|void*| -∗ t ↦|void*| -∗ d ↦|void*| -∗
      WPs Goto "#0" {{ dealloc_blocks rt get a fn tr t d, dealloc_post a fn tr t d Q }}) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hbody". iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|fn [|tr [|t [|d [|? ?]]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hfn & Htr & Ht & Hd & _)".
      iExists (dealloc_post a fn tr t d Q). iSplitL.
      + by iApply ("Hbody" with "[$Ha] Hfn Htr Ht Hd").
      + iIntros (v) "(Ha & Hfn & Htr & Ht & Hd & HQ)". by iFrame.
  Qed.

  Lemma wps_dealloc_invoke rt get a fn tr t d target p Q :
    pointer_word a p -∗ pointer_word fn target -∗ tr ↦|void*| -∗ t ↦|void*| -∗ d ↦|void*| -∗
    WP call_ptr target p {{ _, Q }} -∗
    WPs Goto "#3" {{ dealloc_blocks rt get a fn tr t d, dealloc_post a fn tr t d Q }}.
  Proof.
    iIntros "Ha Hfn Htr Ht Hd Hcall".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply (read_cursor with "Hfn"). iIntros "Hfn".
    simpl. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hfn") as "Hfn".
    by iFrame.
  Qed.
End Frame.
