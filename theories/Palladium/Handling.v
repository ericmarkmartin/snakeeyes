From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length Pending.

(* A callback profile preserving the world, with separate conditions
   on its normal and exceptional exits. A false condition makes that
   branch unreachable. *)
Section Hook.
  Context `{Countable Id}.
  Variable fault : Id.

  Definition unchanged_hook f (normal failed : Prop) :=
    ∀ x (w : sequence_state Id), enabled (hook_action fault f) x w ∧
      ∀ out after, hook_action fault f x w out after ->
        after = w ∧ ((out = Returned tt ∧ normal) ∨ (out = Raised fault ∧ failed)).

  Lemma optional_failure : unchanged_hook MayFail True True.
  Proof.
    intros x w. split.
    - exists (Returned tt), w. split; [by left|done].
    - intros out after [[-> | ->] ->]; [split; last left|split; last right]; done.
  Qed.

  Lemma always_fails : unchanged_hook AbortCall False True.
  Proof.
    intros x w. split; first by exists (Raised fault), w.
    intros out after [-> ->]. split; first done. by right.
  Qed.

  Lemma always_succeeds : unchanged_hook Keep True False.
  Proof.
    intros x w. split; first by exists (Returned tt), w.
    intros out after [-> ->]. split; first done. by left.
  Qed.
End Hook.

Section Handling.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs model γ δ objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (Γ : env) (x : Id) (Q : postcondition Σ (sequence_state Id) Id).

  Lemma unchanged_operation Γ f x normal failed :
    unchanged_hook fault f normal failed ->
    operation_typed γ δ objects aux (hook_action fault f) Γ x
      (try_post Γ (λ e, (e,unknown)::Γ) normal (λ e, e = fault ∧ failed)).
  Proof.
    intros Hhook. apply typed_by_update. iIntros (w) "Hx Hw Htypes".
    destruct (Hhook x w) as [Hprogress Hout]. iSplit; first done.
    iIntros (r next Hr). destruct (Hout r next Hr) as [-> [[-> Hnormal]|[-> Hfailed]]].
    + iModIntro. rewrite /try_post. by iFrame.
    + iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hx Hw".
      rewrite /try_post /evidence big_sepL_cons /=. by iFrame.
  Qed.

  Lemma try_unchanged Γ zs f i x yes no Q normal failed :
    unchanged_hook fault f normal failed ->
    names Γ !! i = Some x ->
    (normal -> check Γ zs yes Q) ->
    (failed -> check ((fault,unknown)::Γ) zs no Q) ->
    check Γ zs (TryCall f i yes no) Q.
  Proof.
    intros Hhook Hi Hyes Hno.
    eapply TyTryCall with (x := x) (Δ := Γ) (D := λ e, (e,unknown)::Γ)
      (N := normal) (P := λ e, e = fault ∧ failed); [done|done|done| |done|exact Hyes|].
    - by apply unchanged_operation.
    - by intros e [-> Hfailed]; apply Hno.
  Qed.

  Lemma continue_inspection Γ zs i x next Q :
    names Γ !! i = Some x ->
    check Γ zs next Q ->
    check Γ zs (Call InspectRecord i next) Q.
  Proof.
    intros Hi Hnext. eapply TyCall with (Δ := Γ); [exact Hi|done| |exact Hnext].
    apply typed_by_update. iIntros (w) "Hx [Hg Haux] Htypes".
    iDestruct "Hg" as (rs) "[Hs He]".
    iDestruct (root_live with "Hs Hx") as %Hx. iSplit.
    { iPureIntro. by exists (Returned tt), w. }
    iIntros (r next' [_ [-> ->]]). iModIntro. iFrame "Hx Htypes".
    rewrite /graph_runtime. iFrame "Haux". iExists rs. by iFrame.
  Qed.

  Lemma restore_fault Γ zs i Q :
    names Γ !! i = Some fault ->
    (∀ w, evidence Γ w -∗ Q w (Raised fault)) ->
    check Γ zs (RaiseLocal i) Q.
  Proof.
    intros Hi Hpost. eapply TyRaiseLocal; [exact Hi|done| |exact Hpost].
    by iIntros (w) "_ _".
  Qed.
End Handling.
