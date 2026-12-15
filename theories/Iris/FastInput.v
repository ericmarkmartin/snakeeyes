From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Sequence ListConversion FastInput.
From SnakeEyes.Iris Require Import Contract Argument Effects ObjectCall Methods RootedOperation
  Publication IteratorAcquisition ListConversion RootedTest Realization RealizeEffects
  RealizeOwned WithIterator DependentEffect Sequence.

(* The message can be a borrowed C string. Only the diagnostic needs its
   contents. On the exact list or tuple branch the service must provide a
   second root for the same object without modifying the abstract world. *)
Section Fast.
  Context {Σ : gFunctors} {W O E Q : Type}.
  Variable p : list_conversion W O E.
  Variable base : sequence_ops W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable message : Q -> list Z -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation loan := (logical_handle hold).
  Local Notation fast_path := (fast_input base).
  Local Notation m := (FastInput.model p base).

  Variable impl : conversion_entries Σ O E.
  Variable inspect : binding Σ O bool.
  Variable retain : binding Σ O result.
  Variable replace : Q -> binding Σ (O * E) E.

  Definition retain_spec : iProp Σ :=
    (□ ∀ x w, ⌜fast_path w x = true⌝ -∗ hold x -∗ runtime w None -∗
      run retain x (λ out, ⌜out = Returned x⌝ ∗ hold x ∗ hold x ∗ runtime w None))%I.
  Definition operations : iProp Σ :=
    rooted_test runtime hold fast_path inspect ∗ retain_spec ∗
    services p runtime hold impl ∗
    □ ∀ q msg, explanation_spec runtime hold (is_type_error p)
      (explain base msg) (message q msg) (replace q).
  Definition shape := forall x msg w y after,
    fast_path w x = false -> slow p base x msg w (Returned y) after ->
    exact base ListPayload after y = true.
  Definition implemented := realizable inspect /\ realizable retain /\
    ListConversion.implemented impl /\ (forall q, realizable (replace q)).

  Definition process q := branch inspect retain (ListConversion.entry impl (replace q) BorrowInput).
  Definition entry := dependent_binding
    (λ pair : O * Q, reindex_binding (process pair.2) fst).
  Definition raw := publish_binding entry publish_logical.
  Definition published := owned_binding (E:=E) (@eq (option O)) loan raw.

  Lemma run_input x q msg w :
    shape ->
    operations -∗ hold x -∗ message q msg -∗ runtime w None -∗
    run_effect runtime entry (x,q) (fast m x msg) w
      (λ out _, (hold x ∗ message q msg) ∗ success_refs hold out).
  Proof.
    iIntros (Hshape) "(#Htest & #Hretain & #Hservice & #Hreplace) Hx Hmsg Hw".
    rewrite /entry dependent_effect reindexed_effect.
    iApply (run_branch runtime hold fast_path inspect retain
      (ListConversion.entry impl (replace q) BorrowInput) x w _ with "Htest Hx Hw").
    iIntros "Hx Hw". destruct (fast_path w x) eqn:Hfast.
    - iApply (run_wand retain with "(Hretain [//] Hx Hw)").
      iIntros (r) "(-> & Hx & Hr & Hw)". iExists w. iFrame.
      iPureIntro. by apply (exact_at p base x msg w Hfast).
    - iPoseProof (run_conversion p runtime hold impl (explain base msg) (message q msg)
        (replace q) BorrowInput x w with "Hservice Hreplace Hmsg Hx Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hrun) "((Hmsg & Hx & Hr) & Hw)".
      iExists after. iFrame. iPureIntro. apply (selected _ _ _ _ _ _ _ Hfast).
      split; first done. destruct out as [y|e]; last done.
      exact (Hshape x msg w y after Hfast Hrun).
  Qed.

  Lemma implementation :
    shape -> operations -∗ fast_spec runtime loan m message published.
  Proof.
    intros Hshape. iIntros "#Hops !>" (h q x msg w _) "[-> Hx] Hmsg Hw".
    iApply (publish_run runtime hold _ loan entry publish_logical (x,q) (fast m x msg) w
      (λ _ _, loan x x ∗ message q msg)%I with "[]").
    - iApply logical_publication.
    - iPoseProof (run_input x q msg w Hshape with "Hops Hx Hmsg Hw") as "H".
      iApply (run_effect_wand with "H").
      iIntros (out after _) "[[Hx Hmsg] Hr]". by iFrame.
  Qed.

  Lemma realize : implemented -> realizable entry.
  Proof.
    intros [Htest [Hretain [Hservice Hreplace]]]. unfold entry. apply realize_dependent.
    intros [x q]. apply realize_reindex. unfold process. apply realize_branch.
    - exact Htest.
    - exact Hretain.
    - exact (ListConversion.realize impl _ _ Hservice (Hreplace q)).
  Qed.

  Lemma realize_raw : implemented -> realizable raw.
  Proof.
    intros Himpl. apply realize_publication; first exact (realize Himpl).
    iIntros ([y|e] Φ) "H"; [by iExists (Some y)|by iExists None].
  Qed.

  Lemma realize_published : implemented -> realizable published.
  Proof. intros Himpl. apply realize_owned. exact (realize_raw Himpl). Qed.
End Fast.
