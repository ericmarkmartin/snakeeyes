From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Embedding MainProgram.
From SnakeEyes.Iris Require Import Contract Embedding.

Section Main.
  Context {Σ : gFunctors} {W T I F A N : Type}.
  Variable m : launcher W T I F.
  Variable ops : process_ops Σ W T I.
  Variable count : N -> list text -> Prop.
  Variable inputs returned : argv_kind -> A -> list text -> iProp Σ.
  Variable returning : argv_kind -> paths -> list text -> W -> iProp Σ.
  Local Notation state := (process (host m) ops).

  Definition main_post kind a settings words w result :=
    (returned kind a words ∗ ∃ after, ⌜program m kind settings words w result after⌝ ∗
      state (stopped result) after)%I.

  Definition main_spec kind (entry : binding Σ (N * A) outcome) : iProp Σ :=
    (□ ∀ n a words stale settings w,
      ⌜words ≠ [] ∧ count n words⌝ -∗ inputs kind a words -∗
      state (Dormant stale settings) w -∗ returning kind settings words w -∗
      run entry (n,a) (main_post kind a settings words w))%I.

  Lemma run_shortcut kind entry n a words decoded why stale settings w :
    words ≠ [] -> count n words -> decode m kind w words = Some decoded ->
    direct_plan (List.tl decoded) = Some (Early why) ->
    main_spec kind entry -∗ inputs kind a words -∗ state (Dormant stale settings) w -∗
    returning kind settings words w -∗
    run entry (n,a) (λ result, ⌜result = BeforeRun why⌝ ∗ returned kind a words ∗
      ∃ after, state (Dormant false empty_paths) after)%I.
  Proof.
    iIntros (Hwords Hcount Hd Hplan) "#Hmain Hinputs Hstate Hsafe".
    iApply (run_wand with "(Hmain [] Hinputs Hstate Hsafe)"); first done.
    iIntros (result) "[$ H]". iDestruct "H" as (after Hprogram) "Hstate".
    have -> := shortcut _ _ _ _ _ _ _ _ _ Hd Hplan Hprogram.
    iSplit; first done. by iExists after.
  Qed.

  Lemma run_known_command kind entry n a words name source tail expected stale settings w :
    words ≠ [] -> count n words ->
    decode m kind w words = Some (name :: ascii "-c" :: source :: tail) ->
    (forall t i active requested finished failed closed after,
      run_program m (Command (source ++ [10%Z])) (ascii "-c" :: tail) t i active requested finished ->
      teardown (host m) t i finished failed closed -> free_globals m closed after ->
      exit_code requested failed = expected ∧ keyboard_interrupt m after = false) ->
    main_spec kind entry -∗ inputs kind a words -∗ state (Dormant stale settings) w -∗
    returning kind settings words w -∗
    run entry (n,a) (λ result, ⌜code result = expected⌝ ∗ returned kind a words ∗
      ∃ after, state (Dormant true empty_paths) after)%I.
  Proof.
    iIntros (Hwords Hcount Hd Hstatus) "#Hmain Hinputs Hstate Hsafe".
    iApply (run_wand with "(Hmain [] Hinputs Hstate Hsafe)"); first done.
    iIntros (result) "[$ H]". iDestruct "H" as (after Hprogram) "Hstate".
    iSplit.
    - iPureIntro. eapply command_status; [exact Hd| |exact Hprogram]. intros. by eapply Hstatus.
    - destruct (command _ _ _ _ _ _ _ _ _ _ Hd Hprogram) as
        (requested & failed & interrupted & t & i & active & finished & closed & -> & _).
      by iExists after.
  Qed.
End Main.
