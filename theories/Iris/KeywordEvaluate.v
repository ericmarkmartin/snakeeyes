From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits KeywordCode KeywordScan
  KeywordEvaluate.
From SnakeEyes.Iris Require Import Contract StateStep Realization ParseUnits
  KeywordMachine KeywordRollback.

Module M := SnakeEyes.Runtime.KeywordEvaluate.

(* Realization reduces to six updates. A conversion issues a cleanup
   capability only for a successful, registered write. No header read
   or complete parser transition is assumed by these updates. *)
Section Updates.
  Context {Σ : gFunctors} {W O A Y E D : Type}.
  Variable m : engine W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable held : W -> option E -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable eligible : O -> Prop.
  Variable permit : A -> O -> W -> Prop.

  Definition acquired w (r : api_result (option O) E) :=
    match r with
    | Returned (Some x) => held w None x
    | Returned None => runtime w None
    | Raised e => runtime w (Some e)
    end.

  Definition registered a y := exists x w mid,
    permit a x w /\ M.visit m a x w = (Returned (y,true),mid).

  Definition pin_step := step
    (λ x w, (⌜eligible x⌝ ∗ runtime w None)%I)
    (λ x _, x) (λ x w, held w None x).

  Definition probe_step := step
    (λ _ w, runtime w None)
    (λ key w, (fetch m key w).1)
    (λ key w, let r := fetch m key w in acquired r.2 r.1).

  Definition visit_step := step
    (λ arg state, (⌜permit state.1 arg.2 state.2⌝ ∗
      held state.2 None arg.2 ∗ slot state.1 arg.1 Unchanged)%I)
    (λ arg state, (M.visit m state.1 arg.2 state.2).1)
    (λ arg state, let r := M.visit m state.1 arg.2 state.2 in
      (held r.2 (unit_error r.1) arg.2 ∗ slot state.1 arg.1 (initial (step_of r.1)))%I).

  Definition release_step := step
    (λ x state, held state.1 state.2 x)
    (λ _ _, tt) (λ x state, runtime (M.discard m x state.2 state.1) state.2).

  Definition signal_step := step
    (λ _ w, runtime w None)
    (λ why w, (M.signal m why w).1)
    (λ why w, let r := M.signal m why w in runtime r.2 (Some r.1)).

  Definition undo_step := step
    (λ d state, (⌜registered state.1.1 state.1.2⌝ ∗
      slot state.1.1 d (Stored state.1.2) ∗ runtime state.2.2 (Some state.2.1))%I)
    (λ _ _, tt)
    (λ d state, (slot state.1.1 d (Disposed state.1.2) ∗
      runtime (cancel m state.1.1 state.1.2 state.2.1 state.2.2) (Some state.2.1))%I).

  Definition implementation :=
    Services pin_step probe_step visit_step release_step signal_step undo_step.

  Definition temporary w err h x := (⌜h = x⌝ ∗ held w err x)%I.

  Lemma registered_undo a d y :
    registered a y ->
    slot a d (Stored y) -∗ receipt (M.units m) runtime slot undo_step a d (Wrote y true).
  Proof.
    iIntros (Hreg) "Hd". iSplitL "Hd"; first done. iIntros (e w) "Hd Hw".
    iExists ((a,y),(e,w)). iFrame. iSplit; first done. iIntros "[Hd Hw]".
    iExists (cancel m a y e w). by iFrame.
  Qed.

  Lemma implementation_spec :
    ⊢ supports (M.units m) (controls m) runtime slot temporary eligible permit implementation.
  Proof.
    rewrite /supports. repeat iSplit.
    - iIntros "!>" (x w Hx) "Hw". iExists w. iFrame. iSplit; first done.
      iIntros "H". by iFrame.
    - iIntros "!>" (key w past us ds) "Hw Hb Hds". iExists w. iFrame "Hw".
      iIntros "H". iFrame "Hb Hds". rewrite /probed /controls /= /EffectProgram.related.
      destruct (fetch m key w) as [[[x|]|e] mid].
      + iExists x,mid. rewrite /temporary. by iFrame.
      + iExists mid. by iFrame.
      + iExists mid. by iFrame.
    - iIntros "!>" (d h a x w past us ds Hp) "[-> Hx] Hd Hb Hds".
      iExists (a,w). iFrame "Hx Hd". iSplit; first done. iIntros "[Hx Hd]".
      iExists (M.visit m a x w).2. iSplit; first done. iSplitL "Hx"; first by iFrame.
      iFrame "Hds". rewrite /saved /push /=. iFrame "Hb".
      destruct (M.visit m a x w) as [[[y []]|[written e]] mid] eqn:Hv; try by iFrame.
      iApply (registered_undo with "Hd"). by exists x,w,mid.
    - iIntros "!>" (h x w err past us ds) "[-> Hx] Hb Hds".
      iExists (w,err). iFrame "Hx". iIntros "Hw".
      iExists (M.discard m x err w). by iFrame.
    - iIntros "!>" (why w past us ds) "Hw Hb Hds". iExists w. iFrame "Hw".
      iIntros "Hw". iExists (M.signal m why w).2. by iFrame.
  Qed.

  Definition updates :=
    (forall x w, eligible x -> runtime w None ==∗ held w None x) /\
    (forall key w, runtime w None ==∗
      let r := fetch m key w in acquired r.2 r.1) /\
    (forall a x d w, permit a x w -> held w None x -∗ slot a d Unchanged ==∗
      let r := M.visit m a x w in
      held r.2 (unit_error r.1) x ∗ slot a d (initial (step_of r.1))) /\
    (forall x w err, held w err x ==∗ runtime (M.discard m x err w) err) /\
    (forall why w, runtime w None ==∗
      let r := M.signal m why w in runtime r.2 (Some r.1)) /\
    (forall a y d e w, registered a y ->
      slot a d (Stored y) -∗ runtime w (Some e) ==∗
      slot a d (Disposed y) ∗ runtime (cancel m a y e w) (Some e)).

  Lemma engine_available : updates -> available implementation.
  Proof.
    intros (Hp & Hg & Hv & Hr & Hs & Hu).
    rewrite /available. split; [|split; [|split; [|split; [|split]]]]; apply realize_step.
    - iIntros (x w) "[%Hx Hw]". by iApply Hp.
    - exact Hg.
    - iIntros ([d x] [a w]) "(%Hpermit & Hx & Hd)". by iApply (Hv with "Hx Hd").
    - iIntros (x [w err]) "H". by iApply Hr.
    - exact Hs.
    - iIntros (d [[a y] [e w]]) "(%Hreg & Hd & Hw)". by iApply (Hu with "Hd Hw").
  Qed.

  Theorem execute_exact task us ds w :
    admissible eligible task -> length ds = length us -> space task <= length us ->
    safe (M.units m) (controls m) permit task us w ->
    let r := M.run m task us w in
    fresh slot us ds -∗ runtime w None -∗
    run (execute implementation task) ds (λ actual,
      ⌜actual = r.1⌝ ∗ slots slot us ds (outputs r.1) ∗ runtime r.2 (pending (outcome r.1))).
  Proof.
    iIntros (Ha Hds Hspace Hsafe r) "Hd Hw".
    iPoseProof (run_execute _ _ _ _ _ _ _ _ task us ds w Ha Hds Hspace Hsafe
      with "[] Hd Hw") as "H"; first iApply implementation_spec.
    iApply (run_wand with "H"). iIntros (actual) "H".
    iDestruct "H" as (after Hrun) "[Hd Hw]".
    apply (M.run_exact m task us w Hspace) in Hrun as [-> ->]. by iFrame.
  Qed.

  Theorem realize_result task us ds w :
    updates -> admissible eligible task -> length ds = length us -> space task <= length us ->
    safe (M.units m) (controls m) permit task us w ->
    let r := M.run m task us w in
    fresh slot us ds -∗ runtime w None ==∗
    slots slot us ds (outputs r.1) ∗ runtime r.2 (pending (outcome r.1)).
  Proof.
    iIntros (Hu Ha Hds Hspace Hsafe r) "Hd Hw".
    iPoseProof (execute_exact task us ds w Ha Hds Hspace Hsafe with "Hd Hw") as "H".
    iMod (realize_execute _ _ (engine_available Hu) ds _ with "H") as (actual) "[_ H]".
    done.
  Qed.
End Updates.
