From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildGroup.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain.

Record entries (Σ : gFunctors) (O E R : Type) := Entries {
  new : binding Σ nat (api_result R E);
  push : binding Σ (R * O) R;
  publish : binding Σ R O;
  abandon : binding Σ (R * E) unit
}.
Arguments Entries {Σ O E R} _ _ _ _.
Arguments new {Σ O E R} _.
Arguments push {Σ O E R} _.
Arguments publish {Σ O E R} _.
Arguments abandon {Σ O E R} _.

Section Group.
  Context {Σ : gFunctors} {W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable ops : sequence W O E R.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : R -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable impl : entries Σ O E R.
  Local Notation task := (job Σ W O E).
  Local Notation drain := (BuildDrain.spec m replace runtime hold raised svc).
  Local Notation result := (api_result O E).

  (* The extra index is the number of uninitialized slots. No proof of
     publication is required for an unfinished list or tuple. *)
  Definition new_spec :=
    (□ ∀ n w, runtime w None -∗ run_effect runtime (new impl) n (allocate ops n) w
      (λ out _, success_refs (λ r, private r n) out))%I.
  Definition push_spec :=
    (□ ∀ r n x w, private r (S n) -∗ hold x -∗ runtime w None -∗
      run (push impl) (r,x) (λ next, ∃ after, ⌜store ops r x w next after⌝ ∗
        private next n ∗ runtime after None))%I.
  Definition publish_spec :=
    (□ ∀ r w, private r 0 -∗ runtime w None -∗
      run (publish impl) r (λ x, ∃ after, ⌜deliver ops r w x after⌝ ∗
        hold x ∗ runtime after None))%I.
  Definition abandon_spec :=
    (□ ∀ r n w e, private r n -∗ runtime w (Some e) -∗
      run (abandon impl) (r,e) (λ _, ∃ after, ⌜cancel ops r e w after⌝ ∗
        runtime after (Some e)))%I.
  Definition spec := (new_spec ∗ push_spec ∗ publish_spec ∗ abandon_spec)%I.

  Local Notation step := (program Σ result).

  Fixpoint fill_ops (jobs : list step) (r : R) : program Σ result :=
    match jobs with
    | [] => invoke (publish impl) r (λ x, finish (Returned x))
    | j :: more => invoke j tt (λ got,
        match got with
        | Returned x => invoke (push impl) (r,x) (fill_ops more)
        | Raised original =>
            invoke (discard_ops svc more original) tt (λ e,
              invoke (abandon impl) (r,e) (λ _, finish (Raised e)))
        end)
    end.

  Definition group_ops (jobs : list step) : program Σ result :=
    invoke (new impl) (length jobs) (λ start,
      match start with
      | Returned r => fill_ops jobs r
      | Raised original => invoke (discard_ops svc jobs original) tt (λ e, finish (Raised e))
      end).

  Definition fill_code (jobs : list task) := fill_ops (code <$> jobs).
  Definition group_code (jobs : list task) := group_ops (code <$> jobs).

  Definition grouped (jobs : list task) :=
    Job (group m replace ops (action <$> jobs)) (group_code jobs) (returned jobs).

  Lemma run_fill jobs r w :
    drain -∗ spec -∗ prepared runtime hold jobs -∗
    private r (length jobs) -∗ runtime w None -∗
    run_effect runtime (fill_code jobs r) tt (fill m replace ops (action <$> jobs) r) w
      (λ out _, returned jobs ∗ success_refs hold out).
  Proof.
    iIntros "#Hsvc (_ & #Hpush & #Hpub & #Habort)".
    iInduction jobs as [|j more] "IH" forall (r w); iIntros "Hjobs Hr Hw".
    - iApply (run_wand with "(Hpub Hr Hw)"). iIntros (x) "H".
      iDestruct "H" as (after Hd) "[Hx Hw]".
      iExists after. iSplit; first by iPureIntro; exists x.
      by rewrite /returned /=; iFrame.
    - iDestruct "Hjobs" as "[Hj Hmore]".
      iApply (run_wand with "(Hj Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hjob) "[[Hback Hx] Hw]". destruct out as [x|err].
      + iApply (run_wand with "(Hpush Hr Hx Hw)"). iIntros (next) "H".
        iDestruct "H" as (written Hwrite) "[Hr Hw]".
        iApply (run_wand with "(IH Hmore Hr Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Htail) "[[Hrest Hresult] Hw]".
        iExists after. iFrame. iPureIntro. exists (Returned x),mid.
        split; first done. by exists next,written.
      + iPoseProof (run_discard m replace runtime hold raised svc more err mid
          with "Hsvc Hmore Hw") as "Hdiscard".
        iApply (run_wand with "Hdiscard"). iIntros (e) "H".
        iDestruct "H" as (cleaned Hd) "[Hrest Hw]".
        iApply (run_wand with "(Habort Hr Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hc) "Hw". iExists after. iSplit.
        * iPureIntro. exists (Raised err),mid. split; first done. by exists e,cleaned.
        * by iFrame.
  Qed.

  Theorem prepare_group jobs :
    drain -∗ spec -∗ prepared runtime hold jobs -∗ ready runtime hold (grouped jobs).
  Proof.
    iIntros "#Hsvc #Himpl Hjobs" (w) "Hw".
    iPoseProof (bi.sep_elim_l with "Himpl") as "#Hnew".
    iPoseProof ("Hnew" $! (length jobs) w with "Hw") as "H".
    rewrite /grouped /run_effect /= /group_code /group_ops length_fmap.
    iApply (run_wand with "H"). iIntros (start) "H".
    iDestruct "H" as (mid Ha) "[Hr Hw]". destruct start as [r|err].
    - iPoseProof (run_fill jobs r mid with "Hsvc Himpl Hjobs Hr Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hfill) "[Hback Hw]".
      iExists after. iFrame. iPureIntro. exists (Returned r),mid. by rewrite length_fmap.
    - iPoseProof (run_discard m replace runtime hold raised svc jobs err mid
        with "Hsvc Hjobs Hw") as "H".
      iApply (run_wand with "H"). iIntros (e) "H".
      iDestruct "H" as (after Hd) "[Hback Hw]". iExists after. iSplit.
      + iPureIntro. exists (Raised err),mid. split; first by rewrite length_fmap.
        by exists e.
      + by iFrame.
  Qed.
End Group.
