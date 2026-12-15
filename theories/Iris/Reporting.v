From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors ExceptionFields Reporting.
From SnakeEyes.Iris Require Import Contract Reference.
Local Open Scope Z_scope.

Section Reporting.
  Context {Σ : gFunctors} {W O E H V R : Type}.
  Variable model : report_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable integer : V -> Z -> Prop.
  Let ev := view (fields model).

  Definition shown p e tb w : iProp Σ :=
    (receiver p (instance ev e) ∗ ∃ after, ⌜display model e tb w after⌝ ∗ runtime after None)%I.

  (* The first argument of PyErr_Display is unused. *)
  Definition display_spec (api : binding Σ (H * H * H) unit) : iProp Σ :=
    (□ ∀ unused p q e tb w, ⌜instance_of ev w (instance ev e) = Some e⌝ -∗
      receiver p (instance ev e) -∗ live q tb -∗ runtime w None -∗
      run api (unused,p,q) (λ _, live q tb ∗ shown p e tb w))%I.

  Definition exception_spec (api : binding Σ H unit) : iProp Σ :=
    (□ ∀ p e w, ⌜instance_of ev w (instance ev e) = Some e⌝ -∗
      receiver p (instance ev e) -∗ runtime w None -∗
      run api p (λ _, shown p e None w))%I.

  Definition reported h obj w e : iProp Σ :=
    (live h obj ∗ ∃ after, ⌜unraisable model e obj w after⌝ ∗ runtime after None)%I.

  Definition unraisable_spec (api : binding Σ H unit) : iProp Σ :=
    (□ ∀ h obj w e, live h obj -∗ runtime w (Some e) -∗
      run api h (λ _, reported h obj w e))%I.

  Definition printed flag w e : iProp Σ :=
    (∃ after, ⌜print_exception model flag e w Finished after⌝ ∗ runtime after None)%I.

  Definition print_spec (api : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w e, ⌜returning model true e w⌝ -∗ runtime w (Some e) -∗
      run api tt (λ _, printed true w e))%I.

  Definition last_vars n := negb (n =? 0).

  Definition print_ex_spec (api : binding Σ V unit) : iProp Σ :=
    (□ ∀ v n w e, ⌜integer v n ∧ returning model (last_vars n) e w⌝ -∗
      runtime w (Some e) -∗ run api v (λ _, printed (last_vars n) w e))%I.

  Lemma run_silent api unused p q e tb w :
    instance_of ev w (instance ev e) = Some e ->
    (forall out mid, lookup model Stderr w out mid ->
        out = Returned (Some (none_object ev)) /\ mid = w) ->
    (forall ready, release model (none_object ev) None w ready -> ready = w) ->
    display_spec api -∗ receiver p (instance ev e) -∗ live q tb -∗ runtime w None -∗
    run api (unused,p,q) (λ _, receiver p (instance ev e) ∗ live q tb ∗ runtime w None)%I.
  Proof.
    iIntros (He Hstderr Hrelease) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! unused p q e tb w with "[//] Hp Hq Hw") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (_) "($ & $ & H)".
    iDestruct "H" as (after Hdisplay) "Hw".
    by rewrite (silent_display _ _ _ _ _ Hstderr Hrelease Hdisplay).
  Qed.

  Lemma run_print_ex api v n w e :
    integer v n -> exits model w e = false ->
    (forall secondary, ~ hook_exit model (snapshot model w e) secondary) ->
    print_ex_spec api -∗ runtime w (Some e) -∗ run api v (λ _, printed (last_vars n) w e).
  Proof.
    iIntros (Hv Hexit Hhook) "#Hapi Hw". iApply ("Hapi" $! v n w e with "[] Hw").
    iPureIntro. split; [done|by apply safe_hook].
  Qed.

  Variable reference : option E -> R -> iProp Σ.

  Lemma run_confirm api take p obj w e :
    unraisable_spec api -∗ take_spec runtime reference take -∗
    live p obj -∗ runtime w (Some e) -∗
    run api p (λ _, run take tt (λ v, reference None v ∗ reported p obj w e)%I).
  Proof.
    iIntros "#Hapi #Htake Hp Hw". iApply (run_wand with "(Hapi Hp Hw)").
    iIntros (_) "[Hp H]". iDestruct "H" as (after Hreport) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[$ Hw]".
    iFrame "Hp". iExists after. by iFrame.
  Qed.
End Reporting.
