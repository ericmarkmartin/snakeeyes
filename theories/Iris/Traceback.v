From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Traceback TracePrinting.
From SnakeEyes.Iris Require Import Contract Reference Effects.
Local Open Scope Z_scope.

Section Frames.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable model : trace_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable reference : option O -> V -> iProp Σ.
  Local Notation status := (api_result unit E).

  (* A complete frame supplies both observations. In particular, a line
     number of -1 does not replace the current exception. *)
  Definition code_spec (api : binding Σ H V) : iProp Σ :=
    (□ ∀ p f info w err, ⌜frame_at model w f = Some info⌝ -∗
      receiver p f -∗ runtime w err -∗
      run api p (λ v, receiver p f ∗ reference (Some (code info)) v ∗ runtime w err))%I.

  Definition line_spec (api : binding Σ H Z) : iProp Σ :=
    (□ ∀ p f info w err, ⌜frame_at model w f = Some info⌝ -∗
      receiver p f -∗ runtime w err -∗
      run api p (λ n, ⌜n = line info⌝ ∗ receiver p f ∗ runtime w err))%I.

  Definition here_spec (api : binding Σ H status) : iProp Σ :=
    (□ ∀ p f info w original, ⌜frame_at model w f = Some info⌝ -∗
      receiver p f -∗ runtime w (Some original) -∗
      run api p (λ out, receiver p f ∗ ∃ after, ⌜here model f info original w out after⌝ ∗
        runtime after (Some (raised original out))))%I.

  Variable exception_ref : option E -> V -> iProp Σ.

  Definition captured p f info w original v : iProp Σ :=
    (receiver p f ∗ ∃ out after,
       ⌜here model f info original w out after ∧ outcome model f info original w out after⌝ ∗
       exception_ref (Some (raised original out)) v ∗ runtime after None)%I.

  Lemma run_capture api take p f info w original :
    frame_at model w f = Some info ->
    here_spec api -∗ take_spec runtime exception_ref take -∗
    receiver p f -∗ runtime w (Some original) -∗
    run api p (λ _, run take tt (captured p f info w original)).
  Proof.
    iIntros (Hframe) "#Hapi #Htake Hp Hw".
    iApply (run_wand with "(Hapi [//] Hp Hw)"). iIntros (out) "[Hp H]".
    iDestruct "H" as (after Hhere) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Href Hw]".
    iFrame "Hp". iExists out, after. iFrame. iPureIntro. split; [done|by apply here_outcome].
  Qed.
End Frames.

Section Print.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable model : print_model W O E.
  Variable maximum : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Local Notation status := (api_result unit E).

  Definition print_spec (api : binding Σ (H * H) status) : iProp Σ :=
    ((□ ∀ p q root file w, ⌜printable model w root file⌝ -∗ live p root -∗
        receiver q file -∗ runtime w None -∗
        run_effect runtime api (p,q) (print_trace model maximum root file) w
          (λ _ _, live p root ∗ receiver q file)) ∧
     (□ ∀ p q w, live p None -∗ runtime w None -∗
        run api (p,q) (λ out, ⌜out = Returned tt⌝ ∗ live p None ∗ runtime w None)))%I.

  Lemma run_disabled api p q tb file w n :
    printable model w (Some tb) file -> n <= 0 ->
    (forall result mid, get_limit model w result mid ->
        result = Returned (Some n) /\ mid = w) ->
    print_spec api -∗ live p (Some tb) -∗ receiver q file -∗ runtime w None -∗
    run api (p,q) (λ out, ⌜out = Returned tt⌝ ∗ live p (Some tb) ∗ receiver q file ∗ runtime w None)%I.
  Proof.
    iIntros (Hprint Hn Hlimit) "[#Hapi _] Hp Hq Hw".
    iApply (run_wand with "(Hapi [//] Hp Hq Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[[$ $] Hw]".
    destruct (disabled _ _ _ _ _ _ _ _ Hn Hlimit Hrun) as [-> ->]. by iFrame.
  Qed.
End Print.
