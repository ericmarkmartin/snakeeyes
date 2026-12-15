From iris.base_logic.lib Require Import ghost_var.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadLocks.
From SnakeEyes.Iris Require Import ThreadLocks.

Definition lockΣ : gFunctors := #[ghost_varΣ bool; ghost_varΣ (option Qp)].

Record lock_names := LockNames { lifetime : gname; owner : gname }.

Section Lock.
  Context `{!ghost_varG Σ bool, !ghost_varG Σ (option Qp)}.
  Implicit Types (γ : lock_names) (q r : Qp) (P : iProp Σ) (slot : option Qp).

  Definition lock_share γ q : iProp Σ := ghost_var (lifetime γ) q true.
  Definition release_token γ q : iProp Σ := ghost_var (owner γ) (1/2) (Some q).
  Definition destroyed γ : iProp Σ := ghost_var (lifetime γ) 1 false.

  (* The available lock protects P. A held lock instead keeps the
     acquirer's share, recording its exact size in the release token. *)
  Definition lock_storage γ P slot : iProp Σ :=
    (ghost_var (owner γ) (1/2) slot ∗
      match slot with
      | None => ghost_var (owner γ) (1/2) (None : option Qp) ∗ P
      | Some q => lock_share γ q
      end)%I.

  Global Instance lock_share_fractional γ : Fractional (lock_share γ).
  Proof. unfold lock_share. apply _. Qed.
  Global Instance lock_share_as_fractional γ q :
    AsFractional (lock_share γ q) (lock_share γ) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_lock P :
    P ==∗ ∃ γ, lock_storage γ P None ∗ lock_share γ 1.
  Proof.
    iIntros "HP". iMod (ghost_var_alloc true) as (life) "Hlive".
    iMod (ghost_var_alloc (None : option Qp)) as (state) "[Hstate Hfree]".
    iModIntro. iExists (LockNames life state). rewrite /lock_storage /lock_share /=. by iFrame.
  Qed.

  Lemma take_lock γ P q :
    lock_storage γ P None -∗ lock_share γ q ==∗
    lock_storage γ P (Some q) ∗ release_token γ q ∗ P.
  Proof.
    iIntros "(Hstate & Hfree & HP) Hq".
    iMod (ghost_var_update_halves (Some q) with "Hstate Hfree") as "[Hstate Htoken]".
    iModIntro. by iFrame.
  Qed.

  Lemma token_matches γ P q slot :
    lock_storage γ P slot -∗ release_token γ q -∗ ⌜slot = Some q⌝.
  Proof. iIntros "[Hs _] Ht". iApply (ghost_var_agree with "Hs Ht"). Qed.

  Lemma token_exclusive γ P q r slot :
    lock_storage γ P slot -∗ release_token γ q -∗ release_token γ r -∗ False.
  Proof.
    iIntros "[Hs _] Ht Hu". rewrite /release_token.
    iCombine "Hs Ht" as "Hfull".
    iDestruct (ghost_var_valid_2 with "Hfull Hu") as %[Hle _].
    iPureIntro. by apply Qp.not_add_le_l in Hle.
  Qed.

  (* No worker identity occurs in the release rule. A different worker
     may return P together with the transferred token. *)
  Lemma return_lock γ P q slot :
    lock_storage γ P slot -∗ release_token γ q -∗ P ==∗
    lock_storage γ P None ∗ lock_share γ q.
  Proof.
    iIntros "Hstore Htoken HP".
    iDestruct (token_matches with "Hstore Htoken") as %->.
    iDestruct "Hstore" as "[Hs Hq]".
    iMod (ghost_var_update_halves (None : option Qp) with "Hs Htoken") as "[Hs Hfree]".
    iModIntro. by iFrame.
  Qed.

  Lemma full_share_free γ P slot :
    lock_storage γ P slot -∗ lock_share γ 1 -∗ ⌜slot = None⌝.
  Proof.
    destruct slot as [r|]; last by iIntros.
    iIntros "[_ Hr] Hq". iDestruct (ghost_var_valid_2 with "Hq Hr") as %[Hle _].
    iPureIntro. by apply Qp.not_add_le_l in Hle.
  Qed.

  Lemma free_lock γ P slot :
    lock_storage γ P slot -∗ lock_share γ 1 ==∗ destroyed γ ∗ P.
  Proof.
    iIntros "Hstore Hfull". iDestruct (full_share_free with "Hstore Hfull") as %->.
    iDestruct "Hstore" as "(_ & _ & $)". iApply (ghost_var_update with "Hfull").
  Qed.

  Lemma destroyed_no_share γ q : destroyed γ -∗ lock_share γ q -∗ False.
  Proof.
    iIntros "Hdead Hq". iDestruct (ghost_var_agree with "Hdead Hq") as %Hbad. discriminate.
  Qed.

  Definition occupied slot := match slot with Some _ => true | None => false end.

  Lemma poll_lock γ P q slot :
    lock_storage γ P slot -∗ lock_share γ q ==∗ ∃ result next,
      ⌜lock_step NormalOperation (plain_request 0) (occupied slot) result (occupied next)⌝ ∗
      lock_storage γ P next ∗ acquisition lock_share release_token P γ q result.
  Proof.
    iIntros "Hstore Hq". destruct slot as [r|].
    - iModIntro. iExists LockFailed, (Some r). iFrame "Hstore Hq".
      iPureIntro. split; first done. right. split; [done|discriminate].
    - iMod (take_lock with "Hstore Hq") as "(Hstore & Htoken & HP)".
      iModIntro. iExists LockAcquired, (Some q). rewrite /acquisition. iSplit; [iPureIntro; split; done|].
      iSplitL "Hstore"; first done. by iFrame.
  Qed.

  Lemma handoff P : P ==∗ ∃ γ, destroyed γ ∗ P.
  Proof.
    iIntros "HP". iMod (new_lock with "HP") as (γ) "[Hstore [Ha Hb]]".
    iMod (take_lock with "Hstore Ha") as "(Hstore & Htoken & HP)".
    iMod (poll_lock with "Hstore Hb") as (r next Hpoll) "[Hstore Hb]".
    destruct (poll_busy _ _ _ Hpoll) as [-> Hbusy].
    iMod (return_lock with "Hstore Htoken HP") as "[Hstore Ha]".
    rewrite /acquisition.
    iMod (take_lock with "Hstore Hb") as "(Hstore & Htoken & HP)".
    iMod (return_lock with "Hstore Htoken HP") as "[Hstore Hb]".
    iCombine "Ha Hb" as "Hfull".
    iMod (free_lock with "Hstore Hfull") as "[Hgone HP]".
    iModIntro. iExists γ. by iFrame.
  Qed.
End Lock.
