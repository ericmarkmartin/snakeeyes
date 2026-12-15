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

  Theorem dispatch_sound keys r :
    covers_table keys implementations ->
    (∀ k a, hit k = Some a -> check (branch k) a) ->
    (∀ a, miss = Some a -> check (remaining []) a) ->
    dispatch_options keys hit miss = Some r ->
    check Γ r.
  Proof.
    intros Hcover Hhit Hmiss Hread.
    eapply typed_pre with (Δ := remaining keys).
    { split; first by rewrite guarded_names.
      intros w. rewrite guarded_evidence //. iIntros "$".
      iPureIntro. intros key _ Hout. by apply Hcover. }
    clear Hcover. induction keys as [|k rest IH] in r, Hread |- *; first by apply Hmiss.
    change (join_dispatch (hit k) (dispatch_options rest hit miss) = Some r) in Hread.
    unfold join_dispatch in Hread.
    destruct (hit k) as [a|] eqn:Ha; last discriminate.
    destruct (dispatch_options rest hit miss) as [b|] eqn:Hb; last discriminate.
    injection Hread as <-. destruct (covered_by_join a b) as [Hleft Hright].
    eapply TyCases with (A := True) (B := True) (L := branch k) (R := remaining rest).
    - rewrite guarded_names. apply unchanged.
    - by rewrite !guarded_names.
    - iIntros (w) "Henv". iDestruct (split_slot k rest w with "Henv") as "[H|H]".
      + iLeft. by iFrame.
      + iRight. by iFrame.
    - intros _. eapply weaken_inferred; first exact Hleft. by apply Hhit.
    - intros _. eapply weaken_inferred; first exact Hright. by apply IH.
  Qed.
End Coverage.
