From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Ownership RootList Size.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership ExpressionBoundary
  ExpressionFrame ExpressionFrameRoots Block ScalarClosure.

Section Roots.
  Context {Name W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable c : scalar_closure Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation body := (returning (scalar_body c)).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation frame := (protected_frame γ heap (private_roots extra)).
  Local Notation hold := (root γ).
  Local Notation held x := (input_roots (body_pool body) (body_inputs (closure_inputs c x))).

  Lemma enter_scalar x w :
    Forall (live (heap w)) (closure_roots c) ->
    hold x -∗ runtime w None ==∗
      hold (code_identity body) ∗ frame (held x) w None.
  Proof.
    rewrite /closure_roots Forall_app. iIntros ([Hcode Hcaptures]) "Hx Hw".
    iAssert (frame [x] w None) with "[Hw Hx]" as "H".
    { by rewrite expose_ledger /list_roots big_sepL_singleton; iFrame. }
    iMod (acquire_temporaries _ _ _ _ _ _ _ Hcaptures with "H") as "H".
    iEval (rewrite expose_ledger) in "H". iDestruct "H" as "[Hw Hargs]".
    iApply (frame_load body γ heap extra (closure_inputs c x) w Hcode with "Hargs Hw").
  Qed.

  (* Returning the size carries no reference. On the other branch
     the exception's root moves to the pending indicator. Unloading
     releases every capture, even if it aliases x or the exception. *)
  Lemma leave_scalar {max} x after (out : api_result (length_value max) Id) :
    hold (code_identity body) -∗
    frame (result_roots (scalar_exit out) ++ held x) after (pending (scalar_exit out)) ==∗
    hold x ∗ runtime after (pending out).
  Proof.
    rewrite scalar_exit_pending. iIntros "Hcode [H Hrefs]".
    iDestruct "H" as (rs) "[Hs He]".
    iEval (rewrite body_argument_roots /closure_inputs !list_roots_app) in "Hrefs".
    iDestruct "Hrefs" as "(Hr & Hpool & Hcaptures & Hx)".
    iMod (release_list_roots _ _ _ (closure_roots c) with "Hs [Hcode Hpool Hcaptures]") as "Hs".
    { by rewrite /closure_roots list_roots_app /body_roots list_roots_cons; iFrame. }
    iEval (rewrite /list_roots big_sepL_singleton) in "Hx".
    iModIntro. iFrame "Hx He". iExists _.
    destruct out as [n|e]; first by iFrame.
    iEval (rewrite /= /list_roots big_sepL_singleton) in "Hr". by iFrame.
  Qed.
End Roots.
