From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Audit.
From SnakeEyes.Iris Require Import Contract Effects Bind Loop GuardedLoop.

(* The index denotes a position in the append-only chain. Read it in
   the current world. A hook can install a successor before returning. *)
Section Native.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable event : text.
  Variable bytes : iProp Σ.
  Local Notation status := (api_result unit E).
  Variable load : binding Σ nat (option C).
  Variable call : binding Σ (C * O) status.

  Definition load_spec :=
    (□ ∀ i w, runtime w None -∗ run load i (λ h,
       ⌜h = nth_error (global_hooks m w) i⌝ ∗ runtime w None))%I.
  Definition call_spec :=
    (□ ∀ i h args w, ⌜nth_error (global_hooks m w) i = Some h⌝ -∗ bytes -∗ hold args -∗ runtime w None -∗
      run_effect runtime call (h,args) (native_call m h event args) w
        (λ _ _, bytes ∗ hold args))%I.

  Definition step args : binding Σ nat (nat + status) :=
    dispatch (λ i, Bind.invoke load i (λ h,
      match h with
      | None => finish (inr (Returned tt))
      | Some hook => Bind.invoke call (hook,args) (λ out,
          match out with
          | Raised e => finish (inr (Raised e))
          | Returned _ => finish (inl (S i))
          end)
      end)).

  Definition pre args (_ : nat) w := (bytes ∗ hold args ∗ runtime w None)%I.
  Definition post args i w (out : status) :=
    (∃ after, ⌜native m event args i w out after⌝ ∗ bytes ∗ hold args ∗
      runtime after (pending out))%I.

  Lemma one args :
    load_spec -∗ call_spec -∗ loop_step (step args) (pre args) (post args).
  Proof.
    iIntros "#Hload #Hcall !>" (i w) "(Hname & Ha & Hw)".
    iApply (run_wand with "(Hload Hw)"). iIntros ([h|]) "[%Hh Hw]".
    - iPoseProof ("Hcall" $! i h args w with "[] Hname Ha Hw") as "H"; first done.
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (mid Hcall) "[[Hname Ha] Hw]". destruct out as [[]|e].
      + iExists mid. iSplitL; first by iFrame.
        iIntros (out) "H". iDestruct "H" as (after Hnext) "H".
        iExists after. iFrame. iPureIntro. eapply NativeNext; eauto.
      + iExists mid. iFrame. iPureIntro. eapply NativeFail; eauto.
    - iExists w. iFrame. iPureIntro. by apply NativeDone.
  Qed.

  Definition entry : binding Σ O status :=
    dispatch (λ args, Bind.invoke (guarded (step args)) 0%nat finish).

  Definition spec (send : binding Σ O status) :=
    (□ ∀ args w, bytes -∗ hold args -∗ runtime w None -∗
      run_effect runtime send args (native m event args 0) w (λ _ _, bytes ∗ hold args))%I.

  Theorem install : load_spec -∗ call_spec -∗ spec entry.
  Proof.
    iIntros "#Hload #Hcall !>" (args w) "Hname Ha Hw".
    iPoseProof (one args with "Hload Hcall") as "#Hstep".
    iPoseProof (implement_loop _ _ _ (guarded (step args)) with "[] Hstep") as "#Hloop".
    { iApply GuardedLoop.fold. }
    iApply (run_wand with "(Hloop [Hname Ha Hw])"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (after Hn) "(Hname & Ha & Hw)".
    iExists after. by iFrame.
  Qed.
End Native.
