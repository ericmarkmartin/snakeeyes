From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ExitCallbacks.
From SnakeEyes.Iris Require Import Contract.

Section Callbacks.
  Context {Σ : gFunctors} {W F V : Type}.
  Variable ops : exit_model W F.
  Variable runtime host : W -> iProp Σ.
  Variable valid : F -> Prop.
  Variable accepted completed : F -> iProp Σ.
  Variable encode : V -> bool -> Prop.
  Variable execute : binding Σ F unit.
  Implicit Types (P Q : iProp Σ) (w : W) (f g : F) (fs : list F).

  (* Cleanup receives a host state after interpreter teardown. The API
     caller transfers a separate one-shot resource per registration. *)
  Definition callback f P : iProp Σ :=
    (∀ w, P -∗ host w -∗ run execute f (λ _, ∃ after,
      ⌜invoke_exit ops f w after⌝ ∗ completed f ∗ host after))%I.

  Definition job f : iProp Σ := (∃ P, callback f P ∗ P)%I.
  Definition jobs fs : iProp Σ := ([∗ list] f ∈ fs, job f)%I.

  Definition offered f P (ok : bool) : iProp Σ :=
    (if ok then accepted f else callback f P ∗ P)%I.

  Definition register_spec (entry : binding Σ F V) : iProp Σ :=
    (□ ∀ f P w, ⌜valid f⌝ -∗ ⌜registration_open ops w⌝ -∗
      callback f P -∗ P -∗ runtime w -∗ run entry f (λ v, ∃ ok after, ⌜encode v ok⌝ ∗
        ⌜registration ops f w ok after⌝ ∗ offered f P ok ∗ runtime after))%I.

  Definition pair_post f g P Q w done : iProp Σ :=
    (∃ after, ⌜register_pair ops f g w done after⌝ ∗ runtime after ∗
      offered f P (match done with Neither => false | _ => true end) ∗
      offered g Q (match done with Both => true | _ => false end))%I.

  Lemma pair_calls entry f g P Q w :
    valid f -> valid g -> registration_open ops w ->
    register_spec entry -∗ callback f P -∗ P -∗ callback g Q -∗ Q -∗ runtime w -∗
    run entry f (λ a, ∃ first, ⌜encode a first⌝ ∗
      if first then run entry g (λ b, ∃ second, ⌜encode b second⌝ ∗
        pair_post f g P Q w (if second then Both else FirstOnly))
      else pair_post f g P Q w Neither)%I.
  Proof.
    iIntros (Hf Hg Hopen) "#Hregister Hfirst HP Hsecond HQ Hw".
    iPoseProof ("Hregister" $! f P w with "[//] [//] Hfirst HP Hw") as "H".
    iApply (run_wand with "H"). iIntros (a) "H".
    iDestruct "H" as (first mid Ha Hreg) "[Hfirst Hmid]". iExists first. iSplit; first done.
    destruct first; last first.
    { iExists mid. iSplit; first done. by iFrame. }
    have Hagain := proj1 (proj2 Hreg).
    iPoseProof ("Hregister" $! g Q mid with "[//] [//] Hsecond HQ Hmid") as "H".
    iApply (run_wand with "H"). iIntros (b) "H".
    iDestruct "H" as (second after Hb Hlast) "[Hsecond Hafter]".
    iExists second. iSplit; first done.
    destruct second; iExists after; iSplit; try (iPureIntro; by exists mid); by iFrame.
  Qed.

  Variable pop : binding Σ F unit.
  Variable flush : binding Σ unit unit.

  Definition pop_spec : iProp Σ :=
    (□ ∀ f fs w, ⌜exit_stack ops w = f :: fs⌝ -∗ host w -∗
      run pop f (λ _, ∃ after, ⌜pop_exit ops f w after⌝ ∗ host after))%I.

  Definition flush_spec : iProp Σ :=
    (□ ∀ w, ⌜exit_stack ops w = []⌝ -∗ host w -∗
      run flush tt (λ _, ∃ after, ⌜finish_exit ops w after⌝ ∗ host after))%I.

  Fixpoint drain_wp fs (Φ : iProp Σ) : iProp Σ :=
    match fs with
    | [] => run flush tt (λ _, Φ)
    | f :: rest => run pop f (λ _, run execute f (λ _, drain_wp rest Φ))
    end.

  Definition results fs : iProp Σ := ([∗ list] f ∈ fs, completed f)%I.

  Lemma drain_continuation fs w (Φ : iProp Σ) :
    exit_stack ops w = fs ->
    pop_spec -∗ flush_spec -∗ jobs fs -∗ host w -∗
    (∀ after, ⌜drain_from ops fs w after⌝ -∗ results fs -∗ host after -∗ Φ) -∗
    drain_wp fs Φ.
  Proof.
    revert w. induction fs as [|f fs IH]; iIntros (w Hstack) "#Hpop #Hflush Hjobs Hw Hdone".
    - iApply (run_wand with "(Hflush [//] Hw)"). iIntros (?) "H".
      iDestruct "H" as (after Hfinish) "Hw". iApply ("Hdone" with "[] [] Hw").
      + iPureIntro. split; done.
      + by rewrite /results big_sepL_nil.
    - iDestruct "Hjobs" as "[Hf Hjobs]". iDestruct "Hf" as (P) "[Hcb HP]".
      iApply (run_wand with "(Hpop [//] Hw)"). iIntros (?) "H".
      iDestruct "H" as (unlocked Hpop) "Hw".
      iApply (run_wand with "(Hcb HP Hw)"). iIntros (?) "H".
      iDestruct "H" as (returned Hcalled) "[Hresult Hw]".
      have Htail : exit_stack ops returned = fs.
      { rewrite (proj2 Hcalled). rewrite (proj1 Hpop) in Hstack. by injection Hstack. }
      iApply (IH _ Htail with "Hpop Hflush Hjobs Hw [Hdone Hresult]").
      iIntros (after Hsteps) "Hrest Hw". iApply ("Hdone" with "[] [Hrest Hresult] Hw").
      + iPureIntro. by exists unlocked, returned.
      + by iFrame.
  Qed.

  Lemma run_exit_stack w :
    pop_spec -∗ flush_spec -∗ jobs (exit_stack ops w) -∗ host w -∗
    drain_wp (exit_stack ops w)
      (∃ after, ⌜drain ops w after⌝ ∗ results (exit_stack ops w) ∗ host after)%I.
  Proof.
    iIntros "Hpop Hflush Hjobs Hw".
    iApply (drain_continuation _ _ _ eq_refl with "Hpop Hflush Hjobs Hw []").
    iIntros (after Hdrain) "Hresults Hw". iExists after. by iFrame.
  Qed.
End Callbacks.
