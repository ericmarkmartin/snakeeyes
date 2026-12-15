From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Recursion.
From SnakeEyes.Iris Require Import Contract.
Local Open Scope Z_scope.

(* A concrete model of the right to leave exactly one active C guard.
   The key is the remaining budget just inside the guard. All older
   guards have larger keys, so only the innermost can be closed. *)
Definition guardsΣ : gFunctors := #[ghost_mapΣ Z unit].
Section Depth.
  Context `{!ghost_mapG Σ Z unit}.
  Definition outstanding γ (remaining : Z) : iProp Σ :=
    (∃ m : gmap Z unit, ⌜∀ k, m !! k = Some tt → remaining <= k⌝ ∗
       ghost_map_auth γ 1 m)%I.
  Definition permit γ (remaining : Z) : iProp Σ := (remaining ↪[γ] tt)%I.

  Lemma begin_guards remaining : ⊢ |==> ∃ γ, outstanding γ remaining.
  Proof.
    iMod (ghost_map_alloc_empty (K:=Z) (V:=unit)) as (γ) "H".
    iModIntro. iExists γ, ∅. iFrame. iPureIntro. intros k. rewrite lookup_empty. discriminate.
  Qed.

  Lemma push_guard γ n :
    outstanding γ n ==∗ outstanding γ (n - 1) ∗ permit γ (n - 1).
  Proof.
    iDestruct 1 as (m Hbound) "Hm".
    iMod (ghost_map_insert (n-1) tt with "Hm") as "[Hm $]".
    { destruct (m !! (n - 1)) as [[]|] eqn:Hk; last done. specialize (Hbound _ Hk). lia. }
    iModIntro. iExists _. iFrame. iPureIntro. intros k Hk.
    apply lookup_insert_Some in Hk as [[-> _]|[_ Hk]]; first lia. specialize (Hbound _ Hk). lia.
  Qed.

  Lemma pop_guard γ n :
    outstanding γ n -∗ permit γ n ==∗ outstanding γ (n + 1).
  Proof.
    iDestruct 1 as (m Hbound) "Hm". iIntros "Htoken".
    iMod (ghost_map_delete with "Hm Htoken") as "Hm". iModIntro. iExists _. iFrame.
    iPureIntro. intros k Hk. apply lookup_delete_Some in Hk as [Hne Hk].
    specialize (Hbound _ Hk). lia.
  Qed.

  Lemma permit_unique γ n m : permit γ n -∗ permit γ m -∗ ⌜n ≠ m⌝.
  Proof. apply ghost_map_elem_ne. Qed.

  Lemma permit_depth γ current issued :
    outstanding γ current -∗ permit γ issued -∗ ⌜current <= issued⌝.
  Proof.
    iDestruct 1 as (m Hbound) "Hm". iIntros "Htoken".
    iDestruct (ghost_map_lookup with "Hm Htoken") as %Hk. iPureIntro. by apply Hbound.
  Qed.

  Lemma cannot_skip_inner γ n :
    outstanding γ (n + 1) -∗ permit γ n -∗ False.
  Proof.
    iIntros "Hstate Hinner".
    iDestruct (permit_depth with "Hstate Hinner") as %Hbound. iPureIntro. lia.
  Qed.
End Depth.

Section Calls.
  Context {Σ : gFunctors} {W E P A : Type}.
  Variable runtime : call_state W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable location : P -> text -> iProp Σ.
  Variable guard : Z -> iProp Σ.

  Definition get_limit_spec (entry : binding Σ unit Z) : iProp Σ :=
    (□ ∀ s err, runtime s err -∗ run entry tt (λ n, ⌜n = py_limit s⌝ ∗ runtime s err))%I.

  Definition set_limit_spec (denotes : A -> Z -> Prop) (entry : binding Σ A unit) : iProp Σ :=
    (□ ∀ a n s err, ⌜denotes a n ∧ Z.of_nat (py_depth s) < n⌝ -∗ runtime s err -∗
      run entry a (λ _, runtime (set_limit n s) err))%I.

  Definition call_permit (out : api_result unit E) (mid : call_state W) :=
    match out with Returned _ => guard (c_left mid) | Raised _ => emp%I end.

  Definition enter_spec (entry : binding Σ P (api_result unit E)) : iProp Σ :=
    (□ ∀ p bytes s, ⌜location_string bytes⌝ -∗ location p bytes -∗ runtime s None -∗
       run entry p (λ out, location p bytes ∗ ∃ mid,
         ⌜enter_call overflow bytes s out mid⌝ ∗ call_permit out mid ∗
         runtime mid (pending_error out)))%I.

  Definition leave_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ s err, guard (c_left s) -∗ runtime s err -∗ run entry tt (λ _, runtime (leave_call s) err))%I.

  Lemma enter_with_room entry p bytes s :
    location_string bytes -> 0 <= c_left s ->
    enter_spec entry -∗ location p bytes -∗ runtime s None -∗
    run entry p (λ out, ⌜out = Returned tt⌝ ∗ location p bytes ∗ guard (c_left s - 1) ∗
      runtime (shift_c (-1) s) None)%I.
  Proof.
    iIntros (Hloc Hroom) "#Hentry Hp Hs".
    iPoseProof ("Hentry" with "[] Hp Hs") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "[$ H]". iDestruct "H" as (mid H) "[Hg Hs]".
    unfold enter_call in H. rewrite (proj2 (Z.ltb_ge _ _) Hroom) in H.
    destruct H as [-> ->]. by iFrame.
  Qed.
End Calls.

Section Representations.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : repr_state W O -> option E -> iProp Σ.
  Variable ops : repr_ops W O E.
  Variable receiver : H -> O -> iProp Σ.
  Variable guard : O -> bool -> iProp Σ.

  Definition repr_permit x (out : api_result repr_entry E) : iProp Σ :=
    match out with Returned (BeginRendering b) => guard x b | _ => emp%I end.

  Definition repr_enter_spec (entry : binding Σ H (api_result repr_entry E)) : iProp Σ :=
    (□ ∀ p x s, receiver p x -∗ runtime s None -∗ run entry p (λ out,
      receiver p x ∗ ∃ mid, ⌜repr_enter ops x s out mid⌝ ∗ repr_permit x out ∗
        runtime mid (pending_error out)))%I.

  Definition repr_leave_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p x recorded s err, ⌜can_leave x recorded s⌝ -∗
       receiver p x -∗ guard x recorded -∗ runtime s err -∗ run entry p (λ _,
         receiver p x ∗ ∃ after, ⌜repr_leave ops x recorded s after⌝ ∗ runtime after err))%I.

  Lemma already_rendering entry p x s :
    In x (active s) -> repr_enter_spec entry -∗ receiver p x -∗ runtime s None -∗
    run entry p (λ out, ⌜out = Returned AlreadyRendering⌝ ∗ receiver p x ∗ runtime s None)%I.
  Proof.
    iIntros (Hin) "#Hapi Hp Hs". iApply (run_wand with "(Hapi Hp Hs)").
    iIntros (out) "[$ H]". iDestruct "H" as (after Hstep) "[_ Hs]".
    destruct (repr_active _ _ _ _ _ Hin Hstep) as [-> ->]. by iFrame.
  Qed.
End Representations.
