From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution ReturnObject FrameLink.

Section Logic.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context `{Hinv : !invGS Σ, !ghost_varG Σ bool,
    !ghost_varG Σ (machine_state (result_world W Id) Id),
    !ghost_varG Σ (machine_state W Id)}.
  Variable π δ ε : gname.
  Local Notation lang := (linked_machine m).
  Local Notation world := (linked_state W Id).
  Local Notation command := (linked_process Id F).

  (* The phase token keeps the program and the operational semantics
     in agreement about which frame is running. Each frame uses its
     own existing state interpretation while it is active. *)
  Definition phase (in_caller : bool) := ghost_var π (1/2) in_caller.
  Definition linked_token (σ : world) :=
    match σ with
    | inl s => (phase false ∗ machine_token δ s)%I
    | inr s => (phase true ∗ machine_token ε s)%I
    end.

  Local Instance linked_iris : irisGS lang Σ :=
    IrisG (Λ := lang) Hinv (λ σ _ _ _, linked_token σ) (λ _, True%I) (λ _, 0)
      (λ _ _ _ _, fupd_intro _ _).

  Definition linked_wp (p : command) (Φ : outcome Id -> iProp Σ) :=
    (WP (p : expr lang) @ NotStuck; ⊤ {{ Φ }})%I.

  (* Lift one side's WP without changing its proof or exposing the
     other side's state. This is the call/return analogue of wp_bind
     for an embedding whose source and target have different states. *)
  Section Embedding.
    Context {V B : Type} `{!ghost_varG Σ (machine_state V Id)}.
    Variable source : runtime_model V Id Slot B.
    Variable wrap : process Id B -> command.
    Variable inject : machine_state V Id -> world.
    Variable in_caller : bool.
    Variable token : gname.
    Hypothesis Hembed : frame_embedding m source wrap inject.
    Local Notation guard := (phase in_caller).
    Local Notation active := (machine_token (W := V) (Id := Id) token).
    Hypothesis Hopen : ∀ σ, guard -∗ linked_token σ -∗
      ∃ s, ⌜σ = inject s⌝ ∗ guard ∗ guard ∗ active s.
    Hypothesis Hclose : ∀ s, guard -∗ active s -∗ linked_token (inject s).

    Lemma link_frame p Φ :
      guard -∗
      program_wp source token p (λ v, guard -∗ linked_wp (wrap (Finished v)) Φ)%I -∗
      linked_wp (wrap p) Φ.
    Proof.
      destruct Hembed as [Hvalue Hforward Hback].
      iIntros "Hg Hwp". iLöb as "IH" forall (p).
      iEval (rewrite /program_wp wp_unfold /wp_pre /=) in "Hwp".
      destruct (finished p) as [v|] eqn:Hval.
      { destruct p; try done. injection Hval as ->.
        iApply (fupd_wp (Λ := lang) NotStuck ⊤ (wrap (Finished v)) Φ).
        iMod "Hwp". iModIntro. by iApply "Hwp". }
      rewrite /linked_wp wp_unfold /wp_pre /= (Hvalue _ Hval).
      iIntros (σ ns κ κs nt) "HI".
      iDestruct (Hopen with "Hg HI") as (s ->) "(Hg & Hkeep & Hs)".
      iMod ("Hwp" $! s ns κ κs nt with "Hs") as "[%Hsafe Hstep]".
      iModIntro. iSplit.
      { iPureIntro. destruct Hsafe as (obs & q & t & forks & -> & -> & Hs).
        exists [], (wrap q), (inject t), []. split; first done. split; first done.
        by apply Hforward. }
      iIntros (q τ efs [-> [-> Hstep]]) "Hcred".
      destruct (Hback _ _ _ _ Hval Hstep) as (r & t & -> & -> & Htrans).
      iMod ("Hstep" $! r t [] with "[] Hcred") as "H"; first done.
      iIntros "!>!>". iMod "H". iModIntro. iMod "H" as "(HI & Hwp & _)".
      iModIntro. iSplitL "Hkeep HI"; first by iApply (Hclose with "Hkeep HI").
      iSplitL; last done. by iApply ("IH" with "Hg Hwp").
    Qed.
  End Embedding.

  Lemma link_callee p next Φ :
    phase false -∗
    program_wp (return_model m) δ p
      (λ v, phase false -∗ linked_wp (Callee (Finished v) next) Φ)%I -∗
    linked_wp (Callee p next) Φ.
  Proof.
    apply (link_frame _ _ _ _ _ (callee_embedding m next)).
    - iIntros ([s|s]) "Hg [Hi Hs]"; first by iExists s; iFrame.
      iDestruct (ghost_var_agree with "Hg Hi") as %Heq. discriminate.
    - by iIntros (s) "$ $".
  Qed.

  Lemma link_caller p Φ :
    phase true -∗
    program_wp m ε p (λ v, phase true -∗ linked_wp (linked_value v) Φ)%I -∗
    linked_wp (Caller p) Φ.
  Proof.
    apply (link_frame _ _ _ _ _ (caller_embedding m)).
    - iIntros ([s|s]) "Hg [Hi Hs]"; last by iExists s; iFrame.
      iDestruct (ghost_var_agree with "Hg Hi") as %Heq. discriminate.
    - by iIntros (s) "$ $".
  Qed.
End Logic.
