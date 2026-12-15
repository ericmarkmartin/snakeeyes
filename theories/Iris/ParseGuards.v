From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits ParseSimple ParseGuards.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSimple.

Section Guards.
  Context {Σ : gFunctors} {W O E H D F : Type}.
  Variable m : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable slot : guard O -> D -> cell_state (W * O) -> iProp Σ.
  Variable probe : binding Σ (D * H) bool.
  Variable publish : binding Σ (D * H) (W * O).
  Variable diagnose : binding Σ (D * H) E.

  Definition guard_binding : binding Σ (D * H) (api_result (W * O) E).
  Proof.
    refine {| run := λ a Q, run probe a (λ pass, if pass then
         run publish a (λ v, Q (Returned v)) else run diagnose a (λ e, Q (Raised e))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([]) "H"; iApply (run_wand with "H"); iIntros (r) "H"; by iApply "Hk".
  Defined.

  Definition probe_spec : iProp Σ :=
    (□ ∀ d h g x w, slot g d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run probe (d,h) (λ pass, ⌜pass = passes m g w x⌝ ∗ slot g d Unchanged ∗
        receiver h x ∗ runtime w None))%I.

  Definition publish_spec : iProp Σ :=
    (□ ∀ d h g x w, ⌜passes m g w x = true⌝ -∗
      slot g d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run publish (d,h) (λ v, ⌜v = (w,x)⌝ ∗ slot g d (Stored v) ∗
        receiver h x ∗ runtime w None))%I.

  Definition diagnose_spec : iProp Σ :=
    (□ ∀ d h g x w, ⌜passes m g w x = false⌝ -∗
      slot g d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run diagnose (d,h) (λ e, ∃ after, ⌜mismatch m g x w e after⌝ ∗
        slot g d Refused ∗ receiver h x ∗ runtime after (Some e)))%I.

  Lemma check_unit :
    probe_spec -∗ publish_spec -∗ diagnose_spec -∗
    get_spec guard_binding (check m) runtime receiver slot.
  Proof.
    iIntros "#Hprobe #Hstore #Herror !>" (d h g x w) "Hd Hh Hw".
    iApply (run_wand with "(Hprobe Hd Hh Hw)").
    iIntros (pass) "(-> & Hd & Hh & Hw)".
    destruct (passes m g w x) eqn:Htest.
    - iApply (run_wand with "(Hstore [//] Hd Hh Hw)").
      iIntros (v) "(-> & Hd & Hh & Hw)". iExists w. iFrame.
      by rewrite /check Htest.
    - iApply (run_wand with "(Herror [//] Hd Hh Hw)").
      iIntros (e) "H". iDestruct "H" as (after Herr) "(Hd & Hh & Hw)".
      iExists after. iFrame. iPureIntro. rewrite /check Htest. by exists e.
  Qed.

  Variable name : F -> text -> iProp Σ.

  Theorem implement_guards n start :
    start_spec (guarded m) runtime receiver name n start -∗
    probe_spec -∗ publish_spec -∗ diagnose_spec -∗
    tuple_spec (guarded m) runtime receiver slot name n
      (tuple_binding (keep_binding guard_binding) no_cleanup start).
  Proof.
    iIntros "Hstart Htest Hstore Herror". iApply (implement_simple with "Hstart").
    by iApply (check_unit with "Htest Hstore Herror").
  Qed.
End Guards.
