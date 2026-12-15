From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadLocks.
From SnakeEyes.Iris Require Import Contract.

Section Locks.
  Context {Σ : gFunctors} {H V : Type}.
  Variable errors : platform_errors.
  Variable share held : H -> Qp -> iProp Σ.
  Variable protected : iProp Σ.
  Variable allocated : V -> option H -> iProp Σ.
  Variable flag_value timeout_value : V -> Z -> Prop.
  Variable result_value : V -> lock_result -> Prop.
  Implicit Types (h : H) (v : V) (q : Qp) (r : lock_result).

  Definition allocate_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ (protected -∗ run entry tt (λ v, ∃ out, allocated v out ∗
      match out with None => protected | Some h => share h 1 end)))%I.

  Definition free_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ h, share h 1 -∗ run entry h (λ _, protected))%I.

  (* Successful acquisition exchanges the caller's share for the
     protected resource and an exclusive release token. Both can move
     to a different worker. An unsuccessful call keeps its share. *)
  Definition acquisition h q r : iProp Σ :=
    match r with
    | LockAcquired => (held h q ∗ protected)%I
    | LockFailed | LockInterrupted => share h q
    end.

  Definition lock_post h q request v : iProp Σ :=
    (∃ r, ⌜allowed_result errors request r⌝ ∗ ⌜result_value v r⌝ ∗ acquisition h q r)%I.

  Definition acquire_spec (entry : binding Σ (H * V) V) : iProp Σ :=
    (□ ∀ h q v flag, ⌜flag_value v flag⌝ -∗ share h q -∗
      run entry (h,v) (lock_post h q (plain_request flag)))%I.

  Definition timed_spec (entry : binding Σ (H * V * V) V) : iProp Σ :=
    (□ ∀ h q timeout flag us intr, ⌜timeout_value timeout us⌝ -∗ ⌜flag_value flag intr⌝ -∗
      share h q -∗ run entry (h,timeout,flag) (lock_post h q (timed_request us intr)))%I.

  Definition release_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ h q, held h q -∗ protected -∗ run entry h (λ _, share h q))%I.

  Lemma allocate_free alloc free :
    allocate_spec alloc -∗ free_spec free -∗ protected -∗
    run alloc tt (λ v, ∃ out, allocated v out ∗
      match out with None => protected | Some h => run free h (λ _, protected) end)%I.
  Proof.
    iIntros "#Halloc #Hfree HP". iApply (run_wand with "(Halloc HP)"). iIntros (v) "H".
    iDestruct "H" as (out) "[Hv H]". iExists out. iFrame "Hv".
    destruct out as [h|]; last done. iApply ("Hfree" with "H").
  Qed.

  Lemma blocking_acquire acquire h q v flag :
    errors = NormalOperation -> flag <> 0%Z -> flag_value v flag ->
    acquire_spec acquire -∗ share h q -∗
    run acquire (h,v) (λ z, ⌜result_value z LockAcquired⌝ ∗ held h q ∗ protected)%I.
  Proof.
    iIntros (Hnormal Hwait Hflag) "#Hapi Hshare".
    iApply (run_wand with "(Hapi [//] Hshare)"). iIntros (z) "H".
    iDestruct "H" as (r Hallowed) "[%Hz H]".
    rewrite Hnormal in Hallowed. have Heq := blocking_success _ _ Hwait Hallowed. subst r. iSplit; done.
  Qed.

  Lemma attempt_calls acquire release h q v :
    flag_value v 0%Z ->
    acquire_spec acquire -∗ release_spec release -∗ share h q -∗
    run acquire (h,v) (λ z, ∃ success : bool,
      ⌜result_value z (if success then LockAcquired else LockFailed)⌝ ∗
      if success then run release h (λ _, share h q) else share h q)%I.
  Proof.
    iIntros (Hflag) "#Hapi #Hrelease Hshare".
    iApply (run_wand with "(Hapi [//] Hshare)"). iIntros (z) "H".
    iDestruct "H" as (r Hallowed) "[%Hz H]". destruct r.
    - iExists false. iSplit; done.
    - iExists true. iSplit; first done. iDestruct "H" as "[Hheld HP]".
      iApply ("Hrelease" with "Hheld HP").
    - exfalso. by apply (no_interrupt _ _ _ Hallowed).
  Qed.

  Lemma retry_interrupted acquire h q timeout flag us intr :
    timeout_value timeout us -> flag_value flag intr ->
    timed_spec acquire -∗ share h q -∗
    run acquire (h,timeout,flag) (λ v, ∃ r, ⌜result_value v r⌝ ∗
      match r with
      | LockInterrupted => ⌜intr <> 0%Z⌝ ∗ share h q
      | _ => acquisition h q r
      end)%I.
  Proof.
    iIntros (Htime Hflag) "#Hapi Hshare".
    iApply (run_wand with "(Hapi [//] [//] Hshare)"). iIntros (v) "H".
    iDestruct "H" as (r Hallowed) "[Hv H]". iExists r. iFrame "Hv".
    destruct r; try done. iSplit; last done. iPureIntro. by eapply timed_interrupt.
  Qed.
End Locks.
