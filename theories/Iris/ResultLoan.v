From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Argument
  LengthConversion Consumption Realization RealizeEffects.

Section Results.
  Context {Σ : gFunctors} {W E A B C : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable keep : B -> iProp Σ.
  Variable live : C -> iProp Σ.

  (* A method produces a temporary while the receiver loan is still
     open. Validation may inspect both objects, including when they
     alias. The continuation consumes just the result resource and
     must return the loan on both exits. *)
  Definition together (args : A * B) := (borrow args.1 ∗ keep args.2)%I.

  Definition result_service (action : A -> B -> effect W C E)
      (entry : binding Σ (A * B) (api_result C E)) : iProp Σ :=
    (□ ∀ a b w, borrow a -∗ keep b -∗ runtime w None -∗
      run_effect runtime entry (a,b) (action a b) w
        (λ out _, borrow a ∗ success_refs live out))%I.

  Variable first : binding Σ A (api_result B E).
  Variable check : binding Σ (A * B) (api_result C E).

  Definition result_entry := dependent_binding (λ a,
    chain_binding first (reindex_binding check (pair a))).

  Lemma implement_result action next :
    loan_operation runtime borrow keep action first -∗ result_service next check -∗
    loan_operation runtime borrow live (λ a, chain (action a) (next a)) result_entry.
  Proof.
    iIntros "#Hcall #Hnext !>" (a w) "Ha Hw".
    iApply (run_chain runtime first (reindex_binding check (pair a))
      a (action a) (next a) w _ _ with "(Hcall Ha Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (b mid _) "[Ha Hb] Hw". by iApply ("Hnext" with "Ha Hb Hw").
  Qed.

  Lemma realize_result :
    realizable first -> realizable check -> realizable result_entry.
  Proof.
    intros Hf Hc a Φ. exact (realize_chain _ _ Hf (realize_reindex check (pair a) Hc) a Φ).
  Qed.

  Variable drop : binding Σ B unit.
  Definition release_entry := cleanup_binding check (reindex_binding drop snd).

  Lemma release_result action release :
    loan_operation runtime together live (λ a, action a.1 a.2) check -∗
    drop_value_spec runtime keep release drop -∗
    result_service (λ a b, cleanup release b (action a b)) release_entry.
  Proof.
    iIntros "#Hcheck #Hdrop !>" (a b w) "Ha Hb Hw".
    iPoseProof ("Hcheck" $! (a,b) w with "[Ha Hb] Hw") as "H"; first by iFrame.
    iApply (run_cleanup runtime check (reindex_binding drop snd) (a,b) (action a b)
      (λ arg, release arg.2) w _ _ with "H").
    iIntros (out mid _) "[[Ha Hb] Hy] Hw".
    iApply (run_wand drop with "(Hdrop Hb Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hd) "Hw". iExists after. by iFrame.
  Qed.

  Lemma realize_release :
    realizable check -> realizable drop -> realizable release_entry.
  Proof. intros Hc Hd. apply realize_cleanup; first done. by apply realize_reindex. Qed.

End Results.

Section Finish.
  Context {Σ : gFunctors} {W E A B C D : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Variable keep : B -> iProp Σ.
  Variable live : C -> iProp Σ.
  Variable check : binding Σ (A * B) (api_result C E).
  Variable final : D -> iProp Σ.
  Variable finish : binding Σ C (api_result D E).

  Lemma finish_result action next :
    result_service runtime borrow keep live action check -∗ consuming runtime live final next finish -∗
    result_service runtime borrow keep final (λ a b, chain (action a b) next)
      (chain_binding check finish).
  Proof.
    iIntros "#Hcheck #Hfinish !>" (a b w) "Ha Hb Hw".
    iApply (run_chain runtime check finish (a,b) (action a b) next w _ _
      with "(Hcheck Ha Hb Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (v mid _) "[Ha Hlive] Hw".
      by iApply (run_effect_frame with "Ha (Hfinish Hlive Hw)").
  Qed.
End Finish.
