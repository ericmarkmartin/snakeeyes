From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CheckedMethod.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan Publication
  RootedOperation StorageRead ResultLoan LengthConversion Consumption Realization RealizeEffects.

Section Check.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E R : Type}.
  Variable m : method_model W Id Slot E.
  Variable key : list Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable live : R -> iProp Σ.
  Local Notation lookup := (find_special (method_attrs m) key).
  Local Notation result := (api_result Id E).
  Local Notation output := (api_result R E).
  Local Notation handle := (logical_handle hold).
  Local Notation operation := (rooted_operation runtime hold).
  Local Notation refs := (success_refs hold).

  Variable get : Id -> binding Σ Id result.
  Variable call : binding Σ Id result.
  Variable release : binding Σ Id unit.
  Variable check : binding Σ (Id * Id) output.
  Variable absent : binding Σ Id output.

  Definition getters := (□ ∀ d, getter_spec m runtime handle hold key d (get d))%I.
  Definition read_method := storage_read runtime (λ w x, Some (lookup w x)).
  Definition cleanup_call := cleanup_binding call release.
  Definition bound_entry d := chain_binding (get d) cleanup_call.
  Definition selected_entry d := result_entry (bound_entry d) check.

  Definition method_entry : binding Σ Id output.
  Proof.
    refine {| run := λ x Φ, run read_method x (λ d,
      run (match d with None => absent | Some obj => selected_entry obj end) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand read_method with "H").
    iIntros (d) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma run_bound d x w :
    lookup w x = Some d -> getters -∗
    operation (invoke m) call -∗ drop_value_spec runtime hold (unbind m) release -∗
    hold x -∗ runtime w None -∗ run_effect runtime (bound_entry d) x (bound_invoke m d x) w
      (λ out _, hold x ∗ refs out).
  Proof.
    iIntros (Hlookup) "#Hget Hcall Hdrop Hx Hw".
    iPoseProof (consume_release runtime hold hold (invoke m) call (unbind m) release
      with "Hcall Hdrop") as "#Hbody".
    iPoseProof ("Hget" $! d x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iApply (run_chain runtime (get d) cleanup_call x (descriptor_value (method_attrs m) d x)
      (λ f, cleanup (unbind m) f (invoke m f)) w _ _ with "H").
    - by iIntros (e mid _) "[[_ $] _]".
    - iIntros (f mid _) "[[_ Hx] Hf] Hw".
      by iApply (run_effect_frame with "Hx (Hbody Hf Hw)").
  Qed.

  Variable validate : Id -> Id -> effect W R E.
  Variable fallback : Id -> effect W R E.

  Theorem implement_method :
    getters -∗ operation (invoke m) call -∗ drop_value_spec runtime hold (unbind m) release -∗
    result_service runtime hold hold live validate check -∗
    loan_operation runtime hold live fallback absent -∗
    loan_operation runtime hold live (method_or m key validate fallback) method_entry.
  Proof.
    iIntros "#Hget #Hcall #Hdrop #Hvalidate #Habsent !>" (x w) "Hx Hw".
    iApply (run_storage_read runtime (λ u y, Some (lookup u y)) w None x (lookup w x)
      with "Hw"); first done.
    iIntros "Hw". unfold run_effect, method_or.
    destruct (lookup w x) as [d|] eqn:Hlookup; last by iApply ("Habsent" with "Hx Hw").
    iPoseProof (run_bound d x w Hlookup with "Hget Hcall Hdrop Hx Hw") as "H".
    iApply (run_chain runtime (bound_entry d) (reindex_binding check (pair x)) x
      (bound_invoke m d x) (validate x) w _ _ with "H").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (tmp mid _) "[Hx Htmp] Hw". by iApply ("Hvalidate" with "Hx Htmp Hw").
  Qed.

  Lemma realize_method :
    (forall d, realizable (get d)) -> realizable call -> realizable release ->
    realizable check -> realizable absent -> realizable method_entry.
  Proof.
    iIntros (Hg Hc Hr Hcheck Ha x Φ) "H".
    iMod (realize_storage_read runtime (λ w y, Some (lookup w y)) x _ with "H") as ([d|]) "H".
    - have Hb : realizable (bound_entry d).
      { apply realize_chain; first apply Hg. by apply realize_cleanup. }
      by iApply (realize_result _ _ Hb Hcheck x).
    - by iApply (Ha x).
  Qed.
End Check.
