From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods OperatorPhase LengthConversion.

(* A receiver may be bundled with an optional assignment value. A key
   can be a logical object or an integer represented without ownership. *)
Definition writing {Σ : gFunctors} {O} (hold : O -> iProp Σ) (a : O * option O) : iProp Σ :=
  (hold a.1 ∗ accepted_ref hold a.2)%I.

Definition no_loan {Σ : gFunctors} {A : Type} (_ : A) := (emp : iProp Σ)%I.

Section Calls.
  Context {Σ : gFunctors} {W E X K R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable left : X -> iProp Σ.
  Variable right : K -> iProp Σ.
  Variable owns : R -> iProp Σ.
  Local Notation result := (api_result R E).
  Local Notation entry := (binding Σ (X * K) result).

  Definition item_call_spec (action : X -> K -> effect W R E) (call : entry) : iProp Σ :=
    (□ ∀ x k w, left x -∗ right k -∗ runtime w None -∗
      run_effect runtime call (x,k) (action x k) w
        (λ out _, left x ∗ right k ∗ success_refs owns out))%I.

  Context {T : Type}.
  Variable tag : X -> K -> W -> T.

  Definition item_choice_spec (read : binding Σ (X * K) T) : iProp Σ :=
    (□ ∀ x k w, left x -∗ right k -∗ runtime w None -∗ run read (x,k) (λ t,
      ⌜t = tag x k w⌝ ∗ left x ∗ right k ∗ runtime w None))%I.

  Definition item_selection (read : binding Σ (X * K) T) (steps : T -> entry) : entry.
  Proof.
    refine {| run := λ a Φ, run read a (λ t, run (steps t) a Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (t) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition selected_item_spec (action : X -> K -> effect W R E) t (call : entry) : iProp Σ :=
    (□ ∀ x k w, ⌜tag x k w = t⌝ -∗ left x -∗ right k -∗ runtime w None -∗
      run_effect runtime call (x,k) (action x k) w
        (λ out _, left x ∗ right k ∗ success_refs owns out))%I.

  Lemma selected_item action t call :
    item_call_spec action call -∗ selected_item_spec action t call.
  Proof.
    iIntros "#H !>" (x k w _) "Hx Hk Hw". by iApply ("H" with "Hx Hk Hw").
  Qed.

  Lemma implement_selection (steps : T -> X -> K -> effect W R E) read entries :
    item_choice_spec read -∗ (□ ∀ t, selected_item_spec (steps t) t (entries t)) -∗
    item_call_spec (λ x k w, steps (tag x k w) x k w) (item_selection read entries).
  Proof.
    iIntros "#Hread #Hsteps !>" (x k w) "Hx Hk Hw".
    iApply (run_wand read with "(Hread Hx Hk Hw)"). iIntros (t) "(-> & Hx & Hk & Hw)".
    by iApply ("Hsteps" $! (tag x k w) x k w with "[//] Hx Hk Hw").
  Qed.
End Calls.

Section Indexed.
  Context {Σ : gFunctors} {W E X O R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable owns : R -> iProp Σ.
  Local Notation result := (api_result R E).

  Definition index_spec (convert : O -> effect W Z E) (read : binding Σ O (api_result Z E)) :=
    (□ ∀ k w, hold k -∗ runtime w None -∗
      run_effect runtime read k (convert k) w (λ _ _, hold k))%I.

  Definition index_binding (read : binding Σ O (api_result Z E))
      (entry : binding Σ (X * Z) result) : binding Σ (X * O) result :=
    dependent_binding (λ a : X * O, chain_binding (reindex_binding read snd)
      (reindex_binding entry (λ i, (a.1,i)))).

  (* Conversion runs before dispatch to the integer-indexed API.
     Neither the current slots nor the indexed object are frozen. *)
  Lemma implement_indexed (convert : O -> effect W Z E) action read entry :
    index_spec convert read -∗ item_call_spec runtime receiver no_loan owns action entry -∗
    item_call_spec runtime receiver hold owns (λ x k, chain (convert k) (action x))
      (index_binding read entry).
  Proof.
    iIntros "#Hread #Hentry !>" (x k w) "Hx Hk Hw".
    iApply (run_chain runtime (reindex_binding read snd)
      (reindex_binding entry (λ i, (x,i))) (x,k) (convert k) (action x) w
      (λ _ _, receiver x ∗ hold k)%I with "[Hx Hk Hw] []").
    - iApply (run_effect_frame runtime read k (convert k) w (λ _ _, hold k)
        with "Hx (Hread Hk Hw)").
    - iIntros (e mid _) "[Hx Hk]". by iFrame.
    - iIntros (i mid _) "[Hx Hk] Hw".
      iPoseProof ("Hentry" $! x i mid with "Hx [] Hw") as "H"; first done.
      iApply (run_effect_wand with "H"). iIntros (out after _) "(Hx & _ & Hv)". by iFrame.
  Qed.
End Indexed.
