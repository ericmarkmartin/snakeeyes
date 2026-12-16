From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  FrameOpenTyping FrameProjection.

Section Lift.
  Context {W V : Type} `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable private : V -> option Id -> iProp Σ.

  Definition extended_policy : root_policy Σ V Id :=
    λ v e outside, (policy (view v) e outside ∗ private v e)%I.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation base := (protected_frame γ heap policy).
  Local Notation extended := (protected_frame γ graph extended_policy).

  (* The exact same root ledger appears on both sides. This equivalence
     neither duplicates the private resource nor lends it to the frame. *)
  Lemma split_private held v e :
    extended held v e ⊣⊢ base held (view v) e ∗ private v e.
  Proof.
    iSplit.
    - iIntros "[H Hrefs]". iDestruct "H" as (outside) "(Hs & Hp & He)".
      iFrame "Hrefs He". iExists outside. by iFrame.
    - iIntros "[[H Hrefs] He]". iDestruct "H" as (outside) "[Hs Hp]".
      iFrame "Hrefs". iExists outside. by iFrame.
  Qed.

  Hypothesis Hprivate : ∀ v t e, valid v -> valid t -> steady v t ->
    private v None ==∗ private t e.

  Lemma lift_support held v action action' :
    valid v -> projects_operation view valid steady action action' ->
    supports_expression γ heap policy held (view v) action -∗
    supports_expression γ graph extended_policy held v action'.
  Proof.
    iIntros (Hv Haction) "Hsupport Hpacked".
    iDestruct (split_private with "Hpacked") as "[Hbase Hprivate]".
    iMod ("Hsupport" with "Hbase") as "[%Hen Hsteps]".
    destruct (Haction _ Hv) as [Hprogress Hproject].
    iModIntro. iSplit; first by iPureIntro; apply Hprogress.
    iIntros (out t Hr). destruct (Hproject _ _ Hr) as (Habstract & Ht & Hsteady).
    iMod ("Hsteps" $! out (view t) with "[//]") as "Hframe".
    iMod (Hprivate _ _ _ Hv Ht Hsteady with "Hprivate") as "He".
    iModIntro. iApply split_private. by iFrame.
  Qed.

  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Hypothesis Hprojection : frame_projection view valid steady high low.
  Variable table : pools Id.
  Variable inputs : list (datum Id).

  Lemma lift_frame_support stack op v :
    valid v ->
    frame_support high table inputs γ heap policy stack op (view v) ->
    frame_support low table inputs γ graph extended_policy stack op v.
  Proof.
    intros Hv [Hsupport|Hcall]; last by right.
    destruct (operation_or_request _ _ _ _ _ Hprojection table inputs op stack)
      as [Haction|Hcall]; last by right.
    left. iApply (lift_support _ _ _ _ Hv Haction). by iApply Hsupport.
  Qed.

  Variable post : expression_result Id -> W -> Prop.
  Local Notation high_type := (frame_typed high table inputs γ heap policy post).
  Local Notation low_type := (frame_typed low table inputs γ graph extended_policy
    (λ r t, post r (view t) ∧ valid t)).

  (* A completed nested call may change both components. Its result,
     including a pending exception, is projected into the abstract
     continuation at the actual new world. No equality of the private
     states before and after a call is required. *)
  Theorem lift_frame_typed stack code v :
    valid v -> high_type stack code (view v) -> low_type stack code v.
  Proof.
    intros Hv Htyped. remember (view v) as w eqn:Hw.
    induction Htyped as [d w Hpost|stack op code w Hsupport _ IH Herror] in v, Hv, Hw |- *;
      subst w.
    - by constructor.
    - constructor; first by apply lift_frame_support.
      + intros d t Hstep.
        destruct (project_instruction _ _ _ _ _ Hprojection _ _ _ _ _ _ _ Hv Hstep)
          as [Ha Ht]. by apply (IH d (view t) Ha).
      + intros e t Hstep.
        destruct (project_instruction _ _ _ _ _ Hprojection _ _ _ _ _ _ _ Hv Hstep)
          as [Ha Ht]. split; last done. by apply Herror.
  Qed.
End Lift.
