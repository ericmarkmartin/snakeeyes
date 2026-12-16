From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodChange.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodChange
  Loan RootedOperation ResultLoan LengthConversion Consumption ScalarLoan
  Realization RealizeEffects.
Require SnakeEyes.Iris.WithIterator.

Section Reentry.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable drop : binding Σ O unit.
  Local Notation result := (api_result O E).
  Local Notation status := (api_result unit E).
  Local Notation both := (together hold hold).

  Lemma discard_ok :
    drop_value_spec runtime hold release drop -∗
    consuming runtime hold scalar (discard_result release) (discard_call_binding drop).
  Proof.
    iIntros "#Hdrop !>" (x w) "Hx Hw".
    iApply (run_wand drop with "(Hdrop Hx Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hd) "Hw". iExists after. by iFrame.
  Qed.
  Lemma realize_discard :
    realizable drop -> realizable (discard_call_binding (E:=E) drop).
  Proof.
    iIntros (Hdrop x Φ) "H". iMod (Hdrop x _ with "H") as (_) "H". by iExists (Returned tt).
  Qed.

  Variable notify : O * O -> effect W unit E.
  Variable action : O -> effect W O E.
  Variable enabled : O -> bool.
  Variable first : binding Σ (O * O) status.
  Variable call : binding Σ O result.
  Definition nested_entry := chain_binding call (discard_call_binding drop).
  Definition notify_entry := dependent_binding (λ a : O * O,
    chain_binding first (if enabled a.1 then reindex_binding nested_entry (λ _ : unit, a.1)
                         else pure_binding (λ _ : unit, tt))).

  (* A warning can still hold a temporary while invoking an operation
     on the original receiver. Release the nested result on success.
     On an exception the indicator and both initial loans are returned. *)
  Theorem implement_reentry :
    loan_operation runtime both scalar notify first -∗
    rooted_operation runtime hold action call -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime both scalar
      (λ a, chain (notify a) (λ _, if enabled a.1 then chain (action a.1) (discard_result release)
                                     else succeed tt)) notify_entry.
  Proof.
    iIntros "#Hnotify #Hcall #Hdrop".
    iPoseProof (chain_consumer runtime hold hold scalar call (discard_call_binding drop)
      action (discard_result release) with "Hcall []") as "#Hnested".
    { by iApply (discard_ok with "Hdrop"). }
    iIntros "!>" ([x tmp] w) "Hpair Hw".
    iApply (run_chain runtime first
      (if enabled x then reindex_binding nested_entry (λ _ : unit, x)
                    else pure_binding (λ _ : unit, tt))
      (x,tmp) (notify (x,tmp)) (λ _, if enabled x then chain (action x) (discard_result release)
                                     else succeed tt) w _ _ with "(Hnotify Hpair Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([] mid _) "[[Hx Htmp] _] Hw".
      destruct (enabled x); last by iExists mid; iFrame.
      iApply (run_effect_wand with "(Hnested Hx Hw)").
      iIntros (out after _) "[Hx Hv]". by iFrame.
  Qed.

  Lemma realize_reentry :
    realizable first -> realizable call -> realizable drop -> realizable notify_entry.
  Proof.
    intros Hfirst Hcall Hdrop. apply WithIterator.realize_dependent. intros a.
    apply realize_chain; first done. destruct (enabled a.1); last apply realize_pure.
    apply realize_reindex, realize_chain; first done. by apply realize_discard.
  Qed.
End Reentry.
