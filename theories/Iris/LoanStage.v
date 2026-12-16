From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Argument
  ResultLoan SuccessLoan LengthConversion OnError Realization RealizeEffects.

(* Grow the set of owned temporaries while keeping an independent
   input loan. If acquisition fails release just the original group.
   Otherwise release the extended group in the specified order, on
   either exit from the body. *)
Section Stage.
  Context {Σ : gFunctors} {W A B C D E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable old : B -> iProp Σ.
  Variable extra : C -> iProp Σ.
  Variable result : D -> iProp Σ.
  Variable acquire : binding Σ B (api_result C E).
  Variable body : binding Σ (A * (B * C)) (api_result D E).
  Variable drop : binding Σ B unit.
  Variable drain : binding Σ (B * C) unit.
  Local Notation both := (together old extra).
  Local Notation begin := (on_error_binding acquire drop).
  Local Notation resume := (release_entry body drain).

  Definition stage := dependent_binding (λ a : A * B,
    chain_binding (reindex_binding begin snd)
      (reindex_binding resume (λ c,(a.1,(a.2,c))))).

  Theorem implement_stage make use release finish :
    loan_operation runtime old extra make acquire -∗
    loan_operation runtime (together input both) result (λ a,use a.1 a.2) body -∗
    drop_value_spec runtime old release drop -∗
    drop_value_spec runtime both finish drain -∗
    result_service runtime input old result
      (λ a b,chain (on_error release b (make b))
        (λ c,cleanup finish (b,c) (use a (b,c)))) stage.
  Proof.
    iIntros "#Hmake #Huse #Hdrop #Hfinish".
    iPoseProof (guard_loan runtime old release drop extra make acquire
      with "Hmake Hdrop") as "#Hbegin".
    iPoseProof (release_result runtime input both result body drain use finish
      with "Huse Hfinish") as "#Hresume".
    iIntros "!>" (a b w) "Ha Hb Hw".
    iApply (run_chain runtime begin (reindex_binding resume (λ c,(a,(b,c))))
      b (on_error release b (make b)) (λ c,cleanup finish (b,c) (use a (b,c))) w _ _
      with "[Ha Hb Hw]").
    - iApply (run_effect_frame with "Ha (Hbegin Hb Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (c mid _) "[Ha Hboth] Hw".
      by iApply ("Hresume" $! a (b,c) mid with "Ha Hboth Hw").
  Qed.

  Lemma realize_stage :
    realizable acquire -> realizable body -> realizable drop -> realizable drain ->
    realizable stage.
  Proof.
    intros Hac Huse Hd Hdr.
    have Hbegin : realizable begin by apply realize_on_error.
    have Hresume : realizable resume by apply realize_release.
    intros [a b] Φ.
    exact (realize_chain _ _ Hbegin (realize_reindex _ (λ c,(a,(b,c))) Hresume) b Φ).
  Qed.
End Stage.
