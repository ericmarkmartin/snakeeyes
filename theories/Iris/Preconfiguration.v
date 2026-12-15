From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Preconfiguration.
From SnakeEyes.Iris Require Import Contract Metadata.

Section Preconfiguration.
  Context {Σ : gFunctors} {A P Q : Type}.
  Variable permission : iProp Σ.
  Variable configured : paths -> iProp Σ.
  Variable source : A -> option text -> iProp Σ.
  Variable duplicate : selection -> paths -> text -> iProp Σ.

  (* Only an actual copy needs a returning allocation. The reservation
     can depend on the released field and is consumed once. *)
  Definition space which input settings : iProp Σ :=
    match stored input with
    | None => emp%I
    | Some data => duplicate which settings data
    end.

  Definition set_spec which (entry : binding Σ A unit) : iProp Σ :=
    (□ ∀ p input settings, permission -∗ configured settings -∗ source p input -∗
      space which input settings -∗ run entry p (λ _,
        permission ∗ configured (set which input settings) ∗ source p input))%I.

  Variable null : P.
  Variable wide : P -> Q -> text -> iProp Σ.

  Definition readback which p input settings result : iProp Σ :=
    (permission ∗ source p input ∗
      path_result null configured wide (set which input settings) (key which) result)%I.

  Lemma run_readback which put get p input settings :
    set_spec which put -∗ path_spec null configured wide (key which) get -∗
    permission -∗ configured settings -∗ source p input -∗ space which input settings -∗
    run put p (λ _, run get tt (readback which p input settings)).
  Proof.
    iIntros "#Hput #Hget Hphase Hstate Hp Hspace".
    iApply (run_wand with "(Hput Hphase Hstate Hp Hspace)").
    iIntros (_) "(Hphase & Hstate & Hp)".
    iApply (run_wand with "(Hget Hstate)"). iIntros (result) "H".
    rewrite /readback. by iFrame.
  Qed.

  Definition pair_post second p q first_input second_input settings result : iProp Σ :=
    (permission ∗ source p first_input ∗ source q second_input ∗
      path_result null configured wide (pair_settings second first_input second_input settings)
        ProgramName result)%I.

  Lemma run_pair second put next get p q first_input second_input settings :
    set_spec SetProgram put -∗ set_spec second next -∗
    path_spec null configured wide ProgramName get -∗
    permission -∗ configured settings -∗ source p first_input -∗ source q second_input -∗
    space SetProgram first_input settings -∗
    space second second_input (set SetProgram first_input settings) -∗
    run put p (λ _, run next q (λ _,
      run get tt (pair_post second p q first_input second_input settings))).
  Proof.
    iIntros "#Hput #Hnext #Hget Hphase Hstate Hp Hq Hfirst Hsecond".
    iApply (run_wand with "(Hput Hphase Hstate Hp Hfirst)").
    iIntros (_) "(Hphase & Hstate & Hp)".
    iApply (run_wand with "(Hnext Hphase Hstate Hq Hsecond)").
    iIntros (_) "(Hphase & Hstate & Hq)".
    iEval (rewrite pair_update) in "Hstate".
    iApply (run_wand with "(Hget Hstate)"). iIntros (result) "H".
    rewrite /pair_post. by iFrame.
  Qed.

  Lemma close_readback which p input settings result :
    readback which p input settings result -∗
    permission ∗ configured (set which input settings) ∗ source p input.
  Proof.
    iIntros "($ & $ & H)".
    rewrite /path_result set_field. destruct (stored input) as [data|].
    - iDestruct "H" as "[_ H]". iDestruct "H" as (q) "[Hq Hclose]".
      by iApply "Hclose".
    - by iDestruct "H" as "[_ $]".
  Qed.
End Preconfiguration.
