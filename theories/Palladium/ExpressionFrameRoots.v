From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList Size Methods Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary ExpressionFrame.

Lemma body_argument_roots {Name Id} (body : expression_body Name Id) xs :
  input_roots (body_pool body) (body_inputs xs) = pool_roots (body_pool body) ++ xs.
Proof.
  rewrite /input_roots /body_inputs. f_equal.
  induction xs as [|x xs IH]; first done. by rewrite fmap_cons /= IH.
Qed.

Section Roots.
  Context {Name W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable body : expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation hold := (root γ).
  Local Notation args := (positional_refs hold).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation frame := (protected_frame γ heap (private_roots extra)).
  Local Notation roots xs := (input_roots (body_pool body) (body_inputs xs)).

  (* Borrow the evaluated arguments. Keep the code object alive across
     the entire body, even if a callback replaces the callable's code.
     A separate loan protects each slot in the literal tables. *)
  Lemma frame_load xs w :
    Forall (live (heap w)) (body_roots body) ->
    args xs -∗ runtime w None ==∗
      hold (code_identity body) ∗ frame (roots xs) w None.
  Proof.
    iIntros (Hlive) "Hargs [Hstate Hextra]".
    iDestruct "Hstate" as (rs) "[Hs _]".
    iMod (acquire_list_roots _ _ _ _ Hlive with "Hs") as "[Hs Hpool]".
    iEval (rewrite /body_roots list_roots_cons) in "Hpool".
    iDestruct "Hpool" as "[Hcode Hpool]".
    iModIntro. iFrame "Hcode". iApply (recover_ledger with "Hs Hextra").
    by rewrite body_argument_roots list_roots_app; iFrame.
  Qed.

  (* Only the callee's roots are released. On success, the caller
     receives the owned result. A raised exception's root moves
     directly into the shared runtime's pending indicator. *)
  Lemma frame_unload xs w (out : api_result Id Id) :
    hold (code_identity body) -∗
    frame (result_roots (tagged_exit ObjectValue out) ++ roots xs) w (pending out) ==∗
      args xs ∗ success_refs hold out ∗ runtime w (pending out).
  Proof.
    iIntros "Hcode [H Hrefs]". iDestruct "H" as (rs) "[Hs Hextra]".
    iEval (rewrite body_argument_roots !list_roots_app) in "Hrefs".
    iDestruct "Hrefs" as "(Hresult & Hpool & Hargs)".
    iMod (release_list_roots _ _ _ (body_roots body) with "Hs [Hcode Hpool]") as "Hs".
    { by rewrite /body_roots list_roots_cons; iFrame. }
    iModIntro. iFrame "Hargs Hextra". destruct out as [x|e];
      iEval (rewrite /= /list_roots big_sepL_singleton) in "Hresult".
    - iSplitL "Hresult"; first done. iExists _. by iFrame.
    - iSplitR; first done. iExists _. by iFrame.
  Qed.
End Roots.
