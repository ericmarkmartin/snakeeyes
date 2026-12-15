From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Refinement.

(* Keep one assertion across every normal and exceptional exit. It can
   contain linear permissions but cannot depend on the changing world.
   Attaching it to the first refinement leaves each local root alone. *)
Section Evidence.
  Context {Σ : gFunctors} {W Id : Type}.
  Variable R : iProp Σ.
  Implicit Types (Γ : environment Σ W Id).

  Definition with_resource Γ : environment Σ W Id :=
    match Γ with
    | [] => []
    | (x,T)::rest => (x,λ w y, (T w y ∗ R)%I)::rest
    end.

  Lemma resource_names Γ : names (with_resource Γ) = names Γ.
  Proof. by destruct Γ as [|[x T] rest]. Qed.

  Lemma resource_evidence Γ w :
    names Γ ≠ [] -> evidence (with_resource Γ) w ⊣⊢ evidence Γ w ∗ R.
  Proof.
    destruct Γ as [|[x T] rest]; first done.
    intros _. rewrite /with_resource /evidence !big_sepL_cons /=.
    iSplit; by iIntros "[[$ $] $]".
  Qed.

  Lemma resource_copy x Γ :
    names Γ ≠ [] ->
    entails_env ((x,unknown)::with_resource Γ) (with_resource ((x,unknown)::Γ)).
  Proof.
    intros Hne. split.
    - rewrite resource_names. change (x :: names (with_resource Γ) = x :: names Γ).
      by rewrite resource_names.
    - intros w. rewrite resource_evidence; last done.
      have Hcons Δ : evidence ((x,unknown)::Δ) w ⊣⊢ evidence Δ w
        by rewrite /evidence big_sepL_cons /= /unknown left_id.
      by rewrite !Hcons resource_evidence.
  Qed.
End Evidence.

Section Framing.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable R : iProp Σ.
  Local Notation plus := (with_resource R).
  Local Notation check := (typed_regs m γ δ heap extra).
  Local Notation operation := (operation_typed γ δ heap extra).
  Implicit Types (Γ : environment Σ W Id) (Q : postcondition Σ W Id).

  Lemma operation_frame {A} (action : Id -> W -> api_result A Id -> W -> Prop)
      x Γ K L :
    names Γ ≠ [] -> operation action Γ x K ->
    (∀ after out, K after out ∗ R ⊢ L after out) ->
    operation action (plus Γ) x L.
  Proof.
    iIntros (Hne Hcall Hpost w) "Hx Hw Henv".
    iEval (rewrite (resource_evidence _ _ _ Hne)) in "Henv".
    iDestruct "Henv" as "[Henv HR]".
    iApply (run_wand (transition_binding δ action) with "[Hx Hw Henv]").
    { by iApply (Hcall w with "Hx Hw Henv"). }
    iIntros (r) "H". iDestruct "H" as (after) "(Hx & Hw & HK)".
    iExists after. iFrame "Hx Hw". by iApply (Hpost with "[$HK $HR]").
  Qed.
  Theorem typed_frame Γ zs body Q :
    check Γ zs body Q -> names Γ ≠ [] ->
    check (plus Γ) zs body (λ w out, (Q w out ∗ R)%I).
  Proof.
    intros Htyped. induction Htyped as
      [Γ zs i x next Q Hi _ IH|Γ Δ zs f i x next Q Hi Hnames Hcall _ IH|
       Γ zs i x Q Hi Hlength|Γ zs z Q Hpost|
       Γ D P zs i x next Q Hi Hbind Hnames _ IH|
       Γ zs i z yes no Q Hi _ IHyes _ IHno|Γ zs i z Q Hi Hpost|
       Γ D P zs i n x next Q Hi Hitem Hnames _ IH|
       Γ Δ D N P zs f i x yes no Q Hi Hnames Hsep Htry Hfailure _ IHyes _ IHno|
       Γ zs i e Q Hi Hsep Hvalid Hpost|
       Γ L D A B zs body Q HL HD Hcases _ IHleft _ IHright]; intros Hne.
    - eapply TyCopy with (x := x); first by rewrite resource_names.
      eapply typed_pre; [by apply resource_copy|by apply IH].
    - have HΔ : names Δ ≠ [] by rewrite Hnames.
      eapply TyCall with (x := x) (Δ := plus Δ);
        [by rewrite resource_names|by rewrite !resource_names| |by apply IH].
      eapply operation_frame; [done|exact Hcall|].
      intros w [[]|e]; last done. rewrite /call_post. by rewrite resource_evidence.
    - eapply TyLength with (x := x); first by rewrite resource_names.
      eapply operation_frame; [done|exact Hlength|done].
    - apply TyConstant. iIntros (w) "H".
      iEval (rewrite resource_evidence //) in "H". iDestruct "H" as "[H $]". by iApply Hpost.
    - eapply TyBindLength with (x := x) (D := λ z, plus (D z)) (P := P);
        first by rewrite resource_names.
      + eapply operation_frame; [done|exact Hbind|]. intros w [n|e]; last done.
        iIntros "[[%HP H] HR]". iSplit; first done.
        rewrite resource_evidence; last by rewrite Hnames. by iFrame.
      + intros z Hz. rewrite !resource_names. by apply Hnames.
      + intros z Hz. apply (IH z Hz). by rewrite Hnames.
    - eapply TyIfZero; first exact Hi.
      + intros Hz. by apply IHyes.
      + intros Hz. by apply IHno.
    - eapply TyReturnScalar; first exact Hi. iIntros (w) "H".
      iEval (rewrite resource_evidence //) in "H". iDestruct "H" as "[H $]". by iApply Hpost.
    - eapply TyBindItem with (x := x) (D := λ y, plus (D y)) (P := P);
        first by rewrite resource_names.
      + eapply operation_frame; [done|exact Hitem|]. intros w [y|e]; last done.
        iIntros "[(%HP & $ & H) HR]". iSplit; first done.
        rewrite resource_evidence; last by rewrite Hnames. by iFrame.
      + intros y Hy. rewrite !resource_names. by apply Hnames.
      + intros y Hy. apply (IH y Hy). by rewrite Hnames.
    - have HΔ : names Δ ≠ [] by rewrite Hnames.
      eapply TyTryCall with (x := x) (Δ := plus Δ) (D := λ e, plus (D e)) (N := N) (P := P);
        [by rewrite resource_names|by rewrite !resource_names|done| | | |].
      + eapply operation_frame; [done|exact Htry|]. intros w [u|e];
          iIntros "[[%HP H] HR]"; iSplit; try done.
        * rewrite resource_evidence; last done. by iFrame.
        * rewrite resource_evidence; last by rewrite Hfailure. by iFrame.
      + intros e He. rewrite !resource_names. by apply Hfailure.
      + intros HN. by apply IHyes.
      + intros e He. apply (IHno e He). by rewrite Hfailure.
    - eapply TyRaiseLocal with (e := e); [by rewrite resource_names|done| |].
      + iIntros (w) "Hw H". iEval (rewrite resource_evidence //) in "H".
        iDestruct "H" as "[H _]". by iApply (Hvalid with "Hw H").
      + intros w. rewrite resource_evidence; last done.
        iIntros "[H $]". by iApply Hpost.
    - have H1 : names L ≠ [] by rewrite -HL.
      have H2 : names D ≠ [] by rewrite -HD.
      eapply TyCases with (L := plus L) (R := plus D) (A := A) (B := B);
        [by rewrite !resource_names|by rewrite !resource_names| |by intros HA; apply IHleft|by intros HB; apply IHright].
      intros w. rewrite !resource_evidence //.
      iIntros "[H HR]". iDestruct (Hcases with "H") as "[[%HA H]|[%HB H]]".
      + iLeft. by iFrame.
      + iRight. by iFrame.
  Qed.
End Framing.
