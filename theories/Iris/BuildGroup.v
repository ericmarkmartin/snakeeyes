From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildCollect BuildGroup.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain BuildCollect.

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
  Definition push_spec := write_spec (store ops) runtime hold private (push impl).
  Definition publish_spec :=
    (□ ∀ r w, private r 0 -∗ runtime w None -∗
      run (publish impl) r (λ x, ∃ after, ⌜deliver ops r w x after⌝ ∗
        hold x ∗ runtime after None))%I.
  Definition abandon_spec := cancel_spec (cancel ops) runtime private (abandon impl).
  Definition spec := (new_spec ∗ push_spec ∗ publish_spec ∗ abandon_spec)%I.

  Local Notation step := (program Σ result).

  Definition publication_code r : step := invoke (publish impl) r (λ x, finish (Returned x)).
  Definition fill_ops := collect_ops svc (push impl) (abandon impl) publication_code.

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
    iIntros "#Hsvc (_ & #Hpush & #Hpub & #Habort) Hjobs Hr Hw".
    iPoseProof (run_collect m replace (store ops) (cancel ops) (publication ops)
      runtime hold raised private svc (push impl) (abandon impl) publication_code
      emp jobs r w with "Hsvc Hpush Habort [] Hjobs Hr [//] Hw") as "H"; last first.
    { iApply (run_effect_wand with "H"). by iIntros (o a _) "[[$ _] $]". }
    iIntros "!>" (cursor world) "Hr _ Hw".
    iApply (run_wand with "(Hpub Hr Hw)"). iIntros (x) "H".
    iDestruct "H" as (after Hd) "[Hx Hw]".
    iExists after. iSplit; first by iPureIntro; exists x. by iFrame.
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
