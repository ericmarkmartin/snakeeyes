From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.Iris Require Import Temporary AppendDel.
From SnakeEyes.CAPI Require Import Binary Indexed Reference Binding StringMutation.
From SnakeEyes.CPython Require Import AppendDelBody.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition ad_loan := append_loan (live_argument receiver) owned pointer_value val_of_loc.

  (* A NULL second pointer lends the absent argument and yields no
     ownership. A present one temporarily exposes a receiver. *)
  Lemma ad_loan_from_object test :
    object_loan receiver owned test -∗ ad_loan.
  Proof.
    iIntros "#Hloan !>" (q [x|]) "Hright".
    - iDestruct "Hright" as (p [Hv Hnz]) "Howned".
      rewrite val_to_of_loc in Hv. injection Hv as <-.
      iDestruct ("Hloan" with "Howned") as "(_ & Hx & Hback)".
      iSplitL "Hx"; first by iFrame.
      iIntros "[_ Hx]". iExists q. iSplit; first by iPureIntro; split; [apply val_to_of_loc|].
      by iApply "Hback".
    - iDestruct "Hright" as %Hv. change (val_to_loc (val_of_loc q) = Some NULL_loc) in Hv.
      rewrite val_to_of_loc in Hv. injection Hv as ->.
      iSplit; first done. iIntros "_". iPureIntro. apply val_to_of_loc.
  Qed.

  Theorem wp_append_and_del kind api first dec :
    fntbl_entry api (append_del_body kind first dec) -∗
    append_api model runtime receiver owned kind Keep first -∗
    decref_spec runtime owned (release model) dec -∗ ad_loan -∗
    append_stability model runtime (strong_slot owned) kind -∗
    append_api model runtime receiver owned kind Consume api.
  Proof.
    iIntros "#Hfn Hfirst Hdec Hloan Hstable".
    iEval (rewrite decref_spec_equiv) in "Hdec".
    iPoseProof (run_append_del model (max_int ssize_t) runtime (strong_slot owned)
      (live_argument receiver) owned pointer_value val_of_loc kind
      (projected_binding (λ a : loc * loc, call_pair first a.1 a.2) (λ _, tt)) _
      with "Hfirst Hdec Hloan Hstable") as "#Hcall".
    iIntros "!>" (p q x y w err Hpre) "Hp Hq Hw".
    iApply (wp_append_del_body with "Hfn").
    by iApply ("Hcall" $! p q x y w err with "[] Hp Hq Hw").
  Qed.
End API.
