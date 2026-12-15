From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language.

(* Iris owns one half of the physical state agreement. The other half
   travels with the active interpreter. Only together can they change
   the world or the pending exception after an operational step. *)
Definition machine_token {W Id} `{!ghost_varG Σ (machine_state W Id)}
    (δ : gname) (σ : machine_state W Id) := ghost_var δ (1/2) σ.

Section Lifting.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context `{Hinv : !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation term := (process Id F).
  Local Notation state := (machine_state W Id).

  Local Instance palladium_iris : irisGS (palladium m) Σ :=
    IrisG (Λ := palladium m) Hinv (λ σ _ _ _, token σ) (λ _, True%I) (λ _, 0) (λ _ _ _ _, fupd_intro _ _).

  Definition program_wp (p : term) (Φ : outcome Id -> iProp Σ) :=
    (WP (p : expr (palladium m)) @ NotStuck; ⊤ {{ Φ }})%I.

  Lemma program_wand p Φ Ψ :
    program_wp p Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ program_wp p Ψ.
  Proof. exact (wp_wand (Λ := palladium m) NotStuck ⊤ p Φ Ψ). Qed.

  Lemma program_update p Φ :
    (|==> program_wp p Φ) -∗ program_wp p Φ.
  Proof. iIntros "H". iApply (fupd_wp (Λ := palladium m) NotStuck ⊤ p Φ). by iMod "H". Qed.

  Lemma program_finished out Φ : Φ out -∗ program_wp (Finished out) Φ.
  Proof. iIntros "H". by iApply (wp_value' (Λ := palladium m) NotStuck ⊤ Φ out). Qed.

  Lemma program_step (p : term) (σ : state) Φ :
    (∃ q τ, transition m p σ q τ) ->
    token σ -∗ (∀ q τ, ⌜transition m p σ q τ⌝ -∗ token τ ==∗ program_wp q Φ) -∗
    program_wp p Φ.
  Proof.
    iIntros (Hprogress) "Hstate Hstep".
    iApply (wp_lift_step (Λ := palladium m) NotStuck ⊤ Φ p).
    { destruct Hprogress as (q & τ & Hstep). by destruct Hstep. }
    iIntros (σ0 ns κ κs nt) "HI".
    iDestruct (ghost_var_agree with "HI Hstate") as %->.
    iApply fupd_mask_intro; first set_solver. iIntros "Hclose". iSplit.
    { iPureIntro. by apply reducible_iff. }
    iNext. iIntros (q τ forks Hstep) "_".
    destruct Hstep as (_ & -> & Hstep).
    iMod (ghost_var_update_halves τ with "HI Hstate") as "[HI Hstate]".
    iMod ("Hstep" with "[] Hstate") as "Hwp"; first done.
    iMod "Hclose" as "_". iModIntro. iFrame. done.
  Qed.

  Lemma wp_copy {zs} xs i x next w Φ :
    xs !! i = Some x -> token (w,None) -∗
    (token (w,None) ==∗ program_wp (InFrame (x::xs) zs next) Φ) -∗
    program_wp (InFrame xs zs (Copy i next)) Φ.
  Proof.
    iIntros (Hi) "Hw Hnext". iApply (program_step (InFrame xs zs (Copy i next)) (w,None) Φ with "Hw").
    { do 2 eexists. eapply CopyStep; exact Hi. }
    iIntros (q τ Hstep) "Hw". inversion Hstep as [zs0 ys j y body w0 Hy| | | | | | | | | |]; subst.
    replace y with x by congruence.
    by iApply "Hnext".
  Qed.

  Lemma wp_constant {zs} xs z w Φ :
    token (w,None) -∗ (token (w,None) ==∗ Φ (Returned z)) -∗
    program_wp (InFrame xs zs (ReturnConstant z)) Φ.
  Proof.
    iIntros "Hw Hpost". iApply (program_step (InFrame xs zs (ReturnConstant z)) (w,None) Φ with "Hw").
    { do 2 eexists. apply ConstantStep. }
    iIntros (q τ Hstep) "Hw". inversion Hstep; subst.
    iMod ("Hpost" with "Hw") as "Hpost". iModIntro. by iApply program_finished.
  Qed.
  Lemma wp_branch xs zs i z yes no w Φ :
    zs !! i = Some z -> token (w,None) -∗
    (token (w,None) ==∗ program_wp (InFrame xs zs (branch z yes no)) Φ) -∗
    program_wp (InFrame xs zs (IfZero i yes no)) Φ.
  Proof.
    iIntros (Hi) "Hw Hnext".
    iApply (program_step (InFrame xs zs (IfZero i yes no)) (w,None) Φ with "Hw").
    { do 2 eexists. eapply IfZeroStep; exact Hi. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| | | | |zs0 ys j y yes0 no0 w0 Hy| | | | |]; subst.
    replace y with z by congruence. by iApply "Hnext".
  Qed.

  Lemma wp_scalar xs zs i z w Φ :
    zs !! i = Some z -> token (w,None) -∗
    (token (w,None) ==∗ Φ (Returned z)) -∗ program_wp (InFrame xs zs (ReturnScalar i)) Φ.
  Proof.
    iIntros (Hi) "Hw Hpost".
    iApply (program_step (InFrame xs zs (ReturnScalar i)) (w,None) Φ with "Hw").
    { do 2 eexists. eapply ScalarStep; exact Hi. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| | | | | |zs0 ys j y w0 Hy| | | |]; subst.
    replace y with z by congruence.
    iMod ("Hpost" with "Hw") as "Hpost". iModIntro. by iApply program_finished.
  Qed.

  Lemma wp_capture xs zs e failure w Φ :
    token (w,Some e) -∗ (token (w,None) ==∗ program_wp (InFrame (e :: xs) zs failure) Φ) -∗
    program_wp (Catching xs zs e failure) Φ.
  Proof.
    iIntros "Hw Hnext".
    iApply (program_step (Catching xs zs e failure) (w,Some e) Φ with "Hw").
    { do 2 eexists. apply CaptureStep. }
    iIntros (q τ Hstep) "Hw". inversion Hstep; subst. by iApply "Hnext".
  Qed.

  Lemma wp_raise_local xs zs i e w Φ :
    xs !! i = Some e -> exception_instance m w e ->
    token (w,None) -∗ (token (w,Some e) ==∗ Φ (Raised e)) -∗
    program_wp (InFrame xs zs (RaiseLocal i)) Φ.
  Proof.
    iIntros (Hi Hvalid) "Hw Hpost".
    iApply (program_step (InFrame xs zs (RaiseLocal i)) (w,None) Φ with "Hw").
    { do 2 eexists. eapply RaiseStep; [exact Hi|exact Hvalid]. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| | | | | | | | | |zs0 ys j y w0 Hy _]; subst.
    replace y with e by congruence.
    iMod ("Hpost" with "Hw") as "Hpost". iModIntro. by iApply program_finished.
  Qed.
End Lifting.

Section Adequacy.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ (machine_state W Id)}.

  Theorem program_adequacy (p : process Id F) σ (φ : outcome Id -> Prop) :
    (∀ `{!invGS Σ} δ, machine_token δ σ -∗
      program_wp m δ p (λ v, ⌜φ v⌝%I)) ->
    adequate (Λ := palladium m) NotStuck p σ (λ v _, φ v).
  Proof.
    intros Hprogram. apply (wp_adequacy Σ (palladium m)). intros Hinv κs.
    iMod (ghost_var_alloc σ) as (δ) "[HI Hstate]".
    iExists (λ σ _, machine_token δ σ), (λ _, True%I). iModIntro.
    iFrame "HI". by iApply (Hprogram Hinv δ with "Hstate").
  Qed.
End Adequacy.
