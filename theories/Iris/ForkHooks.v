From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ForkHooks.
From SnakeEyes.Iris Require Import Contract.

Section Hooks.
  Context {Σ : gFunctors} {W F O E V : Type}.
  Variable model : fork_model W F O E.
  Variable runtime frozen : W -> iProp Σ.
  Variable waiting : fork_branch -> W -> iProp Σ.
  Variable returned : V -> Z -> Prop.

  Definition before_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w, ⌜main_ready model w⌝ -∗ runtime w -∗ run entry tt (λ _,
      ∃ stopped, ⌜prepare model w stopped⌝ ∗ frozen stopped))%I.

  (* A host continuation is interpreted in one process. These rules
     never duplicate the caller's resources into a second process. *)
  Definition duplicate_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ stopped, frozen stopped -∗ run entry tt (λ v, ∃ branch copied,
      ⌜returned v (fork_number branch)⌝ ∗ ⌜clone_process model stopped branch copied⌝ ∗
        waiting branch copied))%I.

  Definition after_spec (child : bool) (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ branch copied, ⌜in_child branch = child⌝ -∗ waiting branch copied -∗ run entry tt
      (λ _, ∃ after, ⌜recover model branch copied after⌝ ∗ runtime after))%I.

  Definition fork_post w branch : iProp Σ :=
    (∃ after, ⌜fork_step model w branch after⌝ ∗ runtime after)%I.

  Lemma fork_calls before duplicate parent child w :
    main_ready model w ->
    before_spec before -∗ duplicate_spec duplicate -∗ after_spec false parent -∗
    after_spec true child -∗ runtime w -∗
    run before tt (λ _, run duplicate tt (λ v, ∃ branch, ⌜returned v (fork_number branch)⌝ ∗
      run (if in_child branch then child else parent) tt (λ _, fork_post w branch)))%I.
  Proof.
    iIntros (Hmain) "#Hbefore #Hcopy #Hparent #Hchild Hw".
    iApply (run_wand with "(Hbefore [//] Hw)"). iIntros (u) "H".
    iDestruct "H" as (stopped Hprep) "Hstopped".
    iApply (run_wand with "(Hcopy Hstopped)"). iIntros (v) "H".
    iDestruct "H" as (branch copied Hv Hduplicate) "Hwaiting".
    iExists branch. iSplit; first done.
    iAssert (after_spec (in_child branch) (if in_child branch then child else parent))
      as "#Hafter". { destruct (in_child branch); done. }
    iApply (run_wand with "(Hafter [//] Hwaiting)"). iIntros (r) "H".
    iDestruct "H" as (after Hrecover) "Hafterstate". iExists after. iFrame.
    iPureIntro. by exists stopped, copied.
  Qed.

  Lemma ready_again w branch :
    fork_post w branch -∗ ∃ after, ⌜main_ready model after⌝ ∗ runtime after.
  Proof.
    iIntros "H". iDestruct "H" as (after Hstep) "Hw". iExists after. iFrame.
    iPureIntro. by destruct Hstep as (? & ? & _ & _ & ? & _ & _ & Hready).
  Qed.
End Hooks.

Inductive process_phase := Available | Frozen | Awaiting (branch : fork_branch).

Section Process.
  Context `{!ghost_varG Σ process_phase}.

  Implicit Types (phase other : process_phase).
  Definition process_control γ phase : iProp Σ := ghost_var γ (1/2) phase.
  Definition process_ticket γ phase : iProp Σ := ghost_var γ (1/2) phase.

  Lemma initialize_process :
    ⊢ |==> ∃ γ, process_control γ Available ∗ process_ticket γ Available.
  Proof. iMod (ghost_var_alloc Available) as (γ) "[Ha Hb]". iModIntro. iExists γ. by iFrame. Qed.

  Lemma phase_agreement γ phase other :
    process_control γ phase -∗ process_ticket γ other -∗ ⌜phase = other⌝.
  Proof. apply ghost_var_agree. Qed.

  Lemma unique_continuation γ phase other :
    process_control γ phase -∗ process_ticket γ phase -∗ process_ticket γ other -∗ False.
  Proof.
    iIntros "Ha Hb Hc". rewrite /process_control /process_ticket. iCombine "Ha Hb" as "Hfull".
    iDestruct (ghost_var_valid_2 with "Hfull Hc") as %[Hle _].
    iPureIntro. by apply Qp.not_add_le_l in Hle.
  Qed.

  Lemma freeze_process γ :
    process_control γ Available -∗ process_ticket γ Available ==∗
    process_control γ Frozen ∗ process_ticket γ Frozen.
  Proof. apply ghost_var_update_halves. Qed.

  Lemma observe_branch γ branch :
    process_control γ Frozen -∗ process_ticket γ Frozen ==∗
    process_control γ (Awaiting branch) ∗ process_ticket γ (Awaiting branch).
  Proof. apply ghost_var_update_halves. Qed.

  Lemma resume_process γ branch :
    process_control γ (Awaiting branch) -∗ process_ticket γ (Awaiting branch) ==∗
    process_control γ Available ∗ process_ticket γ Available.
  Proof. apply ghost_var_update_halves. Qed.
End Process.
