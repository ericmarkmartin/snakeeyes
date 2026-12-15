From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildCollect.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain.

Section Collect.
  Context {Σ : gFunctors} {W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable write : R -> O -> W -> R -> W -> Prop.
  Variable cancel : R -> E -> W -> W -> Prop.
  Variable done : R -> effect W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : R -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable push : binding Σ (R * O) R.
  Variable abort : binding Σ (R * E) unit.
  Local Notation task := (job Σ W O E).
  Local Notation result := (api_result O E).
  Local Notation step := (program Σ result).
  Variable complete : R -> step.

  Definition write_spec :=
    (□ ∀ r n x w, private r (S n) -∗ hold x -∗ runtime w None -∗
      run push (r,x) (λ next, ∃ after, ⌜write r x w next after⌝ ∗
        private next n ∗ runtime after None))%I.
  Definition cancel_spec :=
    (□ ∀ r n w e, private r n -∗ runtime w (Some e) -∗
      run abort (r,e) (λ _, ∃ after, ⌜cancel r e w after⌝ ∗
        runtime after (Some e)))%I.
  (* A linear permission, such as the reference to the callable, is
     kept while processing jobs. Only completion may use it. *)
  Variable guard : iProp Σ.
  Definition complete_spec :=
    (□ ∀ r w, private r 0 -∗ guard -∗ runtime w None -∗
      run_effect runtime (complete r) tt (done r) w (λ out _, guard ∗ success_refs hold out))%I.

  Fixpoint collect_ops (jobs : list step) (r : R) : program Σ result :=
    match jobs with
    | [] => complete r
    | j :: more => invoke j tt (λ got,
        match got with
        | Returned x => invoke push (r,x) (collect_ops more)
        | Raised original =>
            invoke (discard_ops svc more original) tt (λ e,
              invoke abort (r,e) (λ _, finish (Raised e)))
        end)
    end.

  Definition collect_code (jobs : list task) := collect_ops (code <$> jobs).

  Theorem run_collect jobs r w :
    BuildDrain.spec m replace runtime hold raised svc -∗
    write_spec -∗ cancel_spec -∗ complete_spec -∗ prepared runtime hold jobs -∗
    private r (length jobs) -∗ guard -∗ runtime w None -∗
    run_effect runtime (collect_code jobs r) tt (collect m replace write cancel done (action <$> jobs) r) w
      (λ out _, (returned jobs ∗ guard) ∗ success_refs hold out).
  Proof.
    iIntros "#Hsvc #Hpush #Habort #Hdone".
    iInduction jobs as [|j more] "IH" forall (r w); iIntros "Hjobs Hr Hg Hw".
    - iApply (run_wand with "(Hdone Hr Hg Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hd) "[[Hg Hx] Hw]".
      iExists after. iSplit; first done. by rewrite /returned /=; iFrame.
    - iDestruct "Hjobs" as "[Hj Hmore]".
      iApply (run_wand with "(Hj Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hjob) "[[Hback Hx] Hw]". destruct out as [x|err].
      + iApply (run_wand with "(Hpush Hr Hx Hw)"). iIntros (next) "H".
        iDestruct "H" as (written Hwrite) "[Hr Hw]".
        iApply (run_wand with "(IH Hmore Hr Hg Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Htail) "[[[Hrest Hg] Hresult] Hw]".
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

End Collect.
