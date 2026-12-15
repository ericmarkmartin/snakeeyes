From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length Refinement
  Analysis InferSound DynamicMethods.

(* A nonempty frame can record an additional fact about the current
   world independently of its object and scalar refinements. *)
Section Guard.
  Context {Σ : gFunctors} {W Id : Type}.
  Variable Γ : environment Σ W Id.
  Variable P : W -> Prop.

  Definition guarded : environment Σ W Id :=
    match Γ with
    | [] => []
    | (a,R) :: Δ => (a, λ w y, (⌜P w⌝ ∗ R w y)%I) :: Δ
    end.

  Lemma guarded_names : names guarded = names Γ.
  Proof. by unfold guarded; destruct Γ as [|[a R] Δ]. Qed.

  Lemma guarded_evidence w :
    Γ ≠ [] -> evidence guarded w ⊣⊢ ⌜P w⌝ ∗ evidence Γ w.
  Proof.
    intros Hne. unfold guarded. destruct Γ as [|[a R] Δ]; first done.
    by rewrite /evidence !big_sepL_cons assoc.
  Qed.
End Guard.

Section Coverage.
  Context {W F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable model : runtime_model W Id length_slot F.
  Variable fault : Id.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable Γ : environment Σ W Id.
  Variable zs : list Z.
  Variable body : code F.
  Variable selected : W -> option length_slot.
  Variable implementations : length_slot -> option (hook * Z).
  Variable branch : length_slot -> environment Σ W Id.
  Variable hit : length_slot -> option report.
  Variable miss : option report.
  Local Notation check Δ r :=
    (typed_regs model γ δ heap extra Δ zs body (observed (admits fault r))).

  (* The residual evidence says that only the remaining keys can
     have a registered body for this call. After all tests fail,
     only the primitive implementation or a missing slot remains. *)
  Definition slot_cases (keys : list length_slot) w :=
    ∀ k, selected w = Some k -> k ∉ keys -> implementations k = None.
  Local Notation remaining keys := (guarded Γ (slot_cases keys)).

  Hypothesis nonempty : Γ ≠ [].
  Hypothesis unchanged : ∀ k, names Γ = names (branch k).
  Hypothesis specialize_case : ∀ k w, selected w = Some k ->
    evidence Γ w -∗ evidence (branch k) w.

  Lemma split_slot k keys w :
    evidence (remaining (k::keys)) w -∗
      evidence (branch k) w ∨ evidence (remaining keys) w.
  Proof.
    rewrite !guarded_evidence //. iIntros "[%Hpossible Henv]".
    destruct (decide (selected w = Some k)) as [Hk|Hk].
    - iLeft. by iApply (specialize_case with "Henv").
    - iRight. iFrame. iPureIntro. intros key Hkey Hout.
      apply Hpossible; first done. rewrite not_elem_of_cons. split; congruence.
  Qed.

  (* The split is independent of the return convention. A client
     supplies a report merge and proves that it covers both exits. *)
  Theorem dispatch_with_sound {A} (merge : A -> A -> A) (P : A -> postcondition Σ W Id)
      (test : length_slot -> option A) (fallback : option A) keys r :
    (∀ a b w out, (P a w out ⊢ P (merge a b) w out) ∧
                   (P b w out ⊢ P (merge a b) w out)) ->
    covers_table keys implementations ->
    (∀ k a, test k = Some a -> typed_regs model γ δ heap extra (branch k) zs body (P a)) ->
    (∀ a, fallback = Some a -> typed_regs model γ δ heap extra (remaining []) zs body (P a)) ->
    dispatch_with merge keys test fallback = Some r ->
    typed_regs model γ δ heap extra Γ zs body (P r).
  Proof.
    intros Hmerge Hcover Hhit Hmiss Hread.
    eapply typed_pre with (Δ := remaining keys).
    { split; first by rewrite guarded_names.
      intros w. rewrite guarded_evidence //. iIntros "$".
      iPureIntro. intros key _ Hout. by apply Hcover. }
    clear Hcover. induction keys as [|k rest IH] in r, Hread |- *; first by apply Hmiss.
    change (merge_dispatch merge (test k) (dispatch_with merge rest test fallback) = Some r) in Hread.
    unfold merge_dispatch in Hread.
    destruct (test k) as [a|] eqn:Ha; last discriminate.
    destruct (dispatch_with merge rest test fallback) as [b|] eqn:Hb; last discriminate.
    injection Hread as <-.
    eapply TyCases with (A := True) (B := True) (L := branch k) (R := remaining rest).
    - rewrite guarded_names. apply unchanged.
    - by rewrite !guarded_names.
    - iIntros (w) "Henv". iDestruct (split_slot k rest w with "Henv") as "[H|H]".
      + iLeft. by iFrame.
      + iRight. by iFrame.
    - intros _. eapply typed_post; first exact (Hhit k a Ha).
      intros w out. exact (proj1 (Hmerge a b w out)).
    - intros _. eapply typed_post; first exact (IH b eq_refl).
      intros w out. exact (proj2 (Hmerge a b w out)).
  Qed.

  Theorem dispatch_sound keys r :
    covers_table keys implementations ->
    (∀ k a, hit k = Some a -> check (branch k) a) ->
    (∀ a, miss = Some a -> check (remaining []) a) ->
    dispatch_options keys hit miss = Some r ->
    check Γ r.
  Proof.
    apply (dispatch_with_sound join_report (λ s, observed (admits fault s)) hit miss).
    intros a b w out. destruct (covered_by_join a b) as [Hleft Hright].
    split; iIntros "%Hout"; iPureIntro.
    - exact (included_result fault _ _ out Hleft Hout).
    - exact (included_result fault _ _ out Hright Hout).
  Qed.
End Coverage.
